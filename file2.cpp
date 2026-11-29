// HybridFileEncryption_Linux.cpp
// Linux C++17 port of the HFE1 hybrid file-encryption project -- IN-PLACE version.
// Build: g++ -std=c++17 -O2 -Wall -Wextra HybridFileEncryption_Linux.cpp -o hfe -lcrypto
//
// HFE1: AES-256-GCM file encryption; RSA-3072-OAEP-SHA-256 wraps the AES key.
// Private RSA key is stored as password-encrypted PKCS#8 PEM.
// Whole-file memory implementation: maximum plaintext size is 1 GiB.
//
// In-place behaviour (no separate output directory):
//   encrypt:  dir/file.txt      -> dir/file.txt.hfe   (original removed)
//   decrypt:  dir/file.txt.hfe  -> dir/file.txt       (.hfe removed)
// Every result is written to a temp file in the same directory, fsync'd, and
// atomically renamed, so a crash never leaves a half-written file. The original
// is only removed AFTER the new file is safely on disk. Existing files are
// never overwritten. Test with copies of your files first.

#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/rand.h>
#include <openssl/rsa.h>
#include <openssl/err.h>
#include <openssl/crypto.h>
#include <openssl/x509.h>
#include <openssl/pkcs12.h>

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#include <termios.h>
#include <sys/stat.h>
#include <unistd.h>

namespace fs = std::filesystem;

static constexpr size_t KEY_N = 32;
static constexpr size_t NONCE_N = 12;
static constexpr size_t TAG_N = 16;
static constexpr uint64_t MAX_FILE = 1024ULL * 1024ULL * 1024ULL;
static constexpr char MAGIC[4] = {'H','F','E','1'};
static constexpr size_t HEADER_N = 32;

static void printOpenSSLError(const std::string& where) {
    std::cerr << where << " failed";
    unsigned long e = ERR_get_error();
    if (e) {
        char buf[256]{};
        ERR_error_string_n(e, buf, sizeof(buf));
        std::cerr << ": " << buf;
    }
    std::cerr << "\n";
}

static void wipe(std::vector<unsigned char>& v) {
    if (!v.empty()) OPENSSL_cleanse(v.data(), v.size());
    v.clear();
}
static void wipe(unsigned char* p, size_t n) {
    if (p && n) OPENSSL_cleanse(p, n);
}

static std::string readPassword(const std::string& prompt) {
    std::cout << prompt << std::flush;
    termios oldt{}, newt{};
    bool changed = (tcgetattr(STDIN_FILENO, &oldt) == 0);
    if (changed) {
        newt = oldt;
        newt.c_lflag &= static_cast<tcflag_t>(~ECHO);
        tcsetattr(STDIN_FILENO, TCSAFLUSH, &newt);
    }
    std::string pass;
    std::getline(std::cin, pass);
    if (changed) {
        tcsetattr(STDIN_FILENO, TCSAFLUSH, &oldt);
        std::cout << "\n";
    }
    return pass;
}

static bool randomBytes(unsigned char* p, size_t n) {
    return n <= static_cast<size_t>(std::numeric_limits<int>::max()) &&
           RAND_bytes(p, static_cast<int>(n)) == 1;
}

static bool readFile(const fs::path& path, std::vector<unsigned char>& out,
                     uint64_t limit) {
    std::error_code ec;
    if (!fs::is_regular_file(path, ec) || ec) {
        std::cerr << "Not a regular file: " << path << "\n";
        return false;
    }
    uintmax_t size = fs::file_size(path, ec);
    if (ec || size > limit || size > std::numeric_limits<size_t>::max()) {
        std::cerr << "File is too large or cannot be sized: " << path << "\n";
        return false;
    }
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        std::cerr << "Cannot open: " << path << "\n";
        return false;
    }
    out.resize(static_cast<size_t>(size));
    if (size && !in.read(reinterpret_cast<char*>(out.data()),
                         static_cast<std::streamsize>(size))) {
        std::cerr << "Failed to read: " << path << "\n";
        wipe(out);
        return false;
    }
    return true;
}

static mode_t fileMode(const fs::path& p) {
    struct stat st{};
    if (stat(p.c_str(), &st) == 0) return st.st_mode & 07777;
    return 0600;
}

static bool hasHfeMagic(const fs::path& p) {
    std::ifstream in(p, std::ios::binary);
    char m[4]{};
    return in.read(m, 4) && std::equal(m, m + 4, MAGIC);
}

// Writes data to a temp file in the SAME directory as `path`, flushes it to
// disk, then atomically renames it into place (never overwrites `path`).
static bool writeAtomic(const fs::path& path, const std::vector<unsigned char>& data,
                        mode_t mode) {
    fs::path dir = path.parent_path();
    if (dir.empty()) dir = ".";
    std::string tmpl = (dir / ".hfe_tmp_XXXXXX").string();
    std::vector<char> tmp(tmpl.begin(), tmpl.end());
    tmp.push_back('\0');
    int fd = mkstemp(tmp.data());
    if (fd < 0) {
        std::cerr << "Cannot create temporary file in " << dir << "\n";
        return false;
    }
    bool ok = true;
    size_t off = 0;
    while (ok && off < data.size()) {
        ssize_t w = ::write(fd, data.data() + off, data.size() - off);
        if (w < 0) { if (errno != EINTR) ok = false; }
        else off += static_cast<size_t>(w);
    }
    ok = ok && fchmod(fd, mode) == 0 && fsync(fd) == 0;
    if (close(fd) != 0) ok = false;
    if (ok && fs::exists(path)) {
        std::cerr << "Refusing to overwrite existing file: " << path << "\n";
        ok = false;
    }
    if (ok && std::rename(tmp.data(), path.c_str()) != 0) ok = false;
    if (!ok) {
        unlink(tmp.data());
        std::cerr << "Failed writing: " << path << "\n";
    }
    return ok;
}


// HFE1 integers are serialized explicitly as little-endian values.
static void putU32LE(unsigned char* p, uint32_t v) {
    for (int i = 0; i < 4; ++i) p[i] = static_cast<unsigned char>(v >> (8 * i));
}
static void putU64LE(unsigned char* p, uint64_t v) {
    for (int i = 0; i < 8; ++i) p[i] = static_cast<unsigned char>(v >> (8 * i));
}
static uint32_t getU32LE(const unsigned char* p) {
    uint32_t v = 0;
    for (int i = 0; i < 4; ++i) v |= uint32_t(p[i]) << (8 * i);
    return v;
}
static uint64_t getU64LE(const unsigned char* p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= uint64_t(p[i]) << (8 * i);
    return v;
}

static std::vector<unsigned char> makeHeader(uint64_t cipherSize,
                                              uint32_t wrappedSize,
                                              const unsigned char nonce[NONCE_N]) {
    std::vector<unsigned char> h(HEADER_N, 0);
    std::copy(MAGIC, MAGIC + 4, h.begin());
    h[4] = 1; // version
    putU64LE(h.data() + 8, cipherSize);
    putU32LE(h.data() + 16, wrappedSize);
    std::copy(nonce, nonce + NONCE_N, h.begin() + 20);
    return h;
}

static EVP_PKEY* loadPrivateKey(const fs::path& path, const std::string& pass) {
    BIO* bio = BIO_new_file(path.c_str(), "rb");
    if (!bio) {
        std::cerr << "Cannot open private key: " << path << "\n";
        return nullptr;
    }
    X509_SIG* encrypted = PEM_read_bio_PKCS8(bio, nullptr, nullptr, nullptr);
    BIO_free(bio);
    if (!encrypted) {
        printOpenSSLError("Read encrypted PKCS#8 private key");
        return nullptr;
    }
    PKCS8_PRIV_KEY_INFO* info = PKCS8_decrypt(
        encrypted, pass.data(), static_cast<int>(pass.size()));
    X509_SIG_free(encrypted);
    if (!info) {
        printOpenSSLError("Decrypt private key (wrong password or damaged key)");
        return nullptr;
    }
    EVP_PKEY* key = EVP_PKCS82PKEY(info);
    PKCS8_PRIV_KEY_INFO_free(info);
    if (!key) printOpenSSLError("Import private key");
    return key;
}

static bool savePrivateKey(EVP_PKEY* key, const fs::path& path,
                           const std::string& pass) {
    PKCS8_PRIV_KEY_INFO* info = EVP_PKEY2PKCS8(key);
    if (!info) {
        printOpenSSLError("Convert private key to PKCS#8");
        return false;
    }
    X509_SIG* encrypted = PKCS8_encrypt(
        -1, EVP_aes_256_cbc(), pass.data(), static_cast<int>(pass.size()),
        nullptr, 0, 200000, info);
    PKCS8_PRIV_KEY_INFO_free(info);
    if (!encrypted) {
        printOpenSSLError("Encrypt private key");
        return false;
    }
    BIO* bio = BIO_new_file(path.c_str(), "wb");
    if (!bio) {
        X509_SIG_free(encrypted);
        std::cerr << "Cannot create private key: " << path << "\n";
        return false;
    }
    bool ok = PEM_write_bio_PKCS8(bio, encrypted) == 1;
    BIO_free(bio);
    X509_SIG_free(encrypted);
    if (!ok) printOpenSSLError("Write private key");
    if (ok) {
        chmod(path.c_str(), 0600);
    }
    return ok;
}

static bool keygen(const fs::path& dir) {
    std::error_code ec;
    if (!fs::exists(dir) && !fs::create_directories(dir, ec)) {
        std::cerr << "Cannot create directory: " << ec.message() << "\n";
        return false;
    }
    if (!fs::is_directory(dir)) {
        std::cerr << "Key location is not a directory.\n";
        return false;
    }
    fs::path pubPath = dir / "public.pem";
    fs::path privPath = dir / "private.pem";
    if (fs::exists(pubPath) || fs::exists(privPath)) {
        std::cerr << "Key files already exist. Choose another directory.\n";
        return false;
    }

    std::string pass = readPassword("Create private-key password (minimum 12 characters): ");
    if (pass.size() < 12) {
        std::cerr << "Password must contain at least 12 characters.\n";
        wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());
        return false;
    }
    std::string confirm = readPassword("Confirm password: ");
    if (pass != confirm) {
        std::cerr << "Passwords do not match.\n";
        wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());
        wipe(reinterpret_cast<unsigned char*>(confirm.data()), confirm.size());
        return false;
    }
    wipe(reinterpret_cast<unsigned char*>(confirm.data()), confirm.size());

    EVP_PKEY_CTX* ctx = EVP_PKEY_CTX_new_id(EVP_PKEY_RSA, nullptr);
    EVP_PKEY* key = nullptr;
    bool ok = ctx && EVP_PKEY_keygen_init(ctx) > 0 &&
              EVP_PKEY_CTX_set_rsa_keygen_bits(ctx, 3072) > 0 &&
              EVP_PKEY_keygen(ctx, &key) > 0;
    EVP_PKEY_CTX_free(ctx);
    if (!ok || !key) {
        printOpenSSLError("Generate RSA-3072 key pair");
        EVP_PKEY_free(key);
        wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());
        return false;
    }

    BIO* pubBio = BIO_new_file(pubPath.c_str(), "wb");
    bool pubOk = pubBio && PEM_write_bio_PUBKEY(pubBio, key) == 1;
    BIO_free(pubBio);
    bool privOk = pubOk && savePrivateKey(key, privPath, pass);
    EVP_PKEY_free(key);
    wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());

    if (!privOk) {
        std::error_code removeError;
        if (pubOk) fs::remove(pubPath, removeError);
        std::cerr << "Key generation failed; check the key directory.\n";
        return false;
    }
    chmod(pubPath.c_str(), 0644);
    std::cout << "\nRSA-3072 key pair generated successfully.\n"
              << "Public key : " << pubPath << "\n"
              << "Private key: " << privPath << "\n"
              << "Keep the private key and its password safe. There is no password reset.\n";
    return true;
}

static bool rsaCrypt(bool encrypt, EVP_PKEY* key,
                     const std::vector<unsigned char>& input,
                     std::vector<unsigned char>& output) {
    EVP_PKEY_CTX* ctx = EVP_PKEY_CTX_new(key, nullptr);
    if (!ctx) {
        printOpenSSLError("Create RSA context");
        return false;
    }
    bool ok = (encrypt ? EVP_PKEY_encrypt_init(ctx) : EVP_PKEY_decrypt_init(ctx)) > 0 &&
              EVP_PKEY_CTX_set_rsa_padding(ctx, RSA_PKCS1_OAEP_PADDING) > 0 &&
              EVP_PKEY_CTX_set_rsa_oaep_md(ctx, EVP_sha256()) > 0 &&
              EVP_PKEY_CTX_set_rsa_mgf1_md(ctx, EVP_sha256()) > 0;
    size_t n = 0;
    if (ok) {
        ok = (encrypt ? EVP_PKEY_encrypt(ctx, nullptr, &n, input.data(), input.size())
                      : EVP_PKEY_decrypt(ctx, nullptr, &n, input.data(), input.size())) > 0;
    }
    if (ok) {
        output.resize(n);
        ok = (encrypt ? EVP_PKEY_encrypt(ctx, output.data(), &n, input.data(), input.size())
                      : EVP_PKEY_decrypt(ctx, output.data(), &n, input.data(), input.size())) > 0;
        if (ok) output.resize(n);
    }
    EVP_PKEY_CTX_free(ctx);
    if (!ok) {
        printOpenSSLError(encrypt ? "RSA-OAEP encryption" : "RSA-OAEP decryption");
        wipe(output);
    }
    return ok;
}

static bool aesGcm(bool encrypt, const unsigned char key[KEY_N],
                   const unsigned char nonce[NONCE_N],
                   const std::vector<unsigned char>& aad,
                   const std::vector<unsigned char>& input,
                   unsigned char tag[TAG_N],
                   std::vector<unsigned char>& output) {
    EVP_CIPHER_CTX* ctx = EVP_CIPHER_CTX_new();
    if (!ctx) {
        printOpenSSLError("Create AES context");
        return false;
    }
    int n = 0, total = 0;
    output.resize(input.size());
    bool ok = true;

    if (encrypt) {
        ok = EVP_EncryptInit_ex(ctx, EVP_aes_256_gcm(), nullptr, nullptr, nullptr) == 1 &&
             EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_SET_IVLEN, NONCE_N, nullptr) == 1 &&
             EVP_EncryptInit_ex(ctx, nullptr, nullptr, key, nonce) == 1;
        if (ok && !aad.empty())
            ok = EVP_EncryptUpdate(ctx, nullptr, &n, aad.data(),
                                   static_cast<int>(aad.size())) == 1;
        if (ok && !input.empty()) {
            ok = EVP_EncryptUpdate(ctx, output.data(), &n, input.data(),
                                   static_cast<int>(input.size())) == 1;
            total = n;
        }
        if (ok) {
            ok = EVP_EncryptFinal_ex(ctx, output.empty() ? nullptr : output.data() + total, &n) == 1;
            total += n;
        }
        if (ok) ok = EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_GET_TAG, TAG_N, tag) == 1;
    } else {
        ok = EVP_DecryptInit_ex(ctx, EVP_aes_256_gcm(), nullptr, nullptr, nullptr) == 1 &&
             EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_SET_IVLEN, NONCE_N, nullptr) == 1 &&
             EVP_DecryptInit_ex(ctx, nullptr, nullptr, key, nonce) == 1;
        if (ok && !aad.empty())
            ok = EVP_DecryptUpdate(ctx, nullptr, &n, aad.data(),
                                   static_cast<int>(aad.size())) == 1;
        if (ok && !input.empty()) {
            ok = EVP_DecryptUpdate(ctx, output.data(), &n, input.data(),
                                   static_cast<int>(input.size())) == 1;
            total = n;
        }
        if (ok) ok = EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_GCM_SET_TAG, TAG_N, tag) == 1;
        if (ok) {
            ok = EVP_DecryptFinal_ex(ctx, output.empty() ? nullptr : output.data() + total, &n) == 1;
            total += n;
        }
    }

    EVP_CIPHER_CTX_free(ctx);
    if (!ok) {
        if (!encrypt) std::cerr << "Authentication failed: wrong key or modified/corrupt file.\n";
        else printOpenSSLError("AES-256-GCM encryption");
        wipe(output);
        return false;
    }
    output.resize(static_cast<size_t>(total));
    return true;
}


// Encrypts inputPath in place: result is inputPath + ".hfe"; original is removed.
static bool encryptFile(const fs::path& pubPath, const fs::path& inputPath) {
    fs::path outputPath = inputPath;
    outputPath += ".hfe";
    if (inputPath.extension() == ".hfe" || hasHfeMagic(inputPath)) {
        std::cerr << "Already HFE1-encrypted, skipping: " << inputPath << "\n";
        return false;
    }
    if (fs::exists(outputPath)) {
        std::cerr << "Refusing to overwrite existing file: " << outputPath << "\n";
        return false;
    }
    std::vector<unsigned char> pubBytes, plain;
    if (!readFile(pubPath, pubBytes, 1024 * 1024) ||
        !readFile(inputPath, plain, MAX_FILE)) {
        wipe(pubBytes); wipe(plain);
        return false;
    }
    BIO* bio = BIO_new_mem_buf(pubBytes.data(), static_cast<int>(pubBytes.size()));
    EVP_PKEY* pubKey = bio ? PEM_read_bio_PUBKEY(bio, nullptr, nullptr, nullptr) : nullptr;
    BIO_free(bio);
    wipe(pubBytes);
    if (!pubKey) {
        printOpenSSLError("Load public key");
        wipe(plain);
        return false;
    }

    std::array<unsigned char, KEY_N> aesKey{};
    std::array<unsigned char, NONCE_N> nonce{};
    std::array<unsigned char, TAG_N> tag{};
    bool ok = randomBytes(aesKey.data(), aesKey.size()) &&
              randomBytes(nonce.data(), nonce.size());
    std::vector<unsigned char> keyInput(aesKey.begin(), aesKey.end()), wrapped;
    if (ok) ok = rsaCrypt(true, pubKey, keyInput, wrapped);
    EVP_PKEY_free(pubKey);
    wipe(keyInput);
    if (!ok || wrapped.size() > UINT32_MAX) {
        std::cerr << "Could not wrap AES key.\n";
        wipe(plain); wipe(wrapped); wipe(aesKey.data(), aesKey.size());
        return false;
    }

    auto header = makeHeader(plain.size(), static_cast<uint32_t>(wrapped.size()), nonce.data());
    std::vector<unsigned char> aad = header;
    aad.insert(aad.end(), wrapped.begin(), wrapped.end());
    std::vector<unsigned char> cipher;
    ok = aesGcm(true, aesKey.data(), nonce.data(), aad, plain, tag.data(), cipher);
    wipe(aesKey.data(), aesKey.size());
    wipe(plain);
    wipe(aad);
    if (!ok) {
        wipe(wrapped); wipe(cipher);
        return false;
    }

    std::vector<unsigned char> package;
    package.reserve(header.size() + wrapped.size() + cipher.size() + TAG_N);
    package.insert(package.end(), header.begin(), header.end());
    package.insert(package.end(), wrapped.begin(), wrapped.end());
    package.insert(package.end(), cipher.begin(), cipher.end());
    package.insert(package.end(), tag.begin(), tag.end());
    ok = writeAtomic(outputPath, package, fileMode(inputPath));
    wipe(wrapped); wipe(cipher); wipe(package);
    if (!ok) return false;
    std::error_code rmEc;
    if (!fs::remove(inputPath, rmEc) || rmEc) {
        std::cerr << "Encrypted file written, but could not remove original: "
                  << inputPath << "\n";
        return false;
    }
    std::cout << "Encrypted in place: " << inputPath << " -> " << outputPath << "\n";
    return true;
}

// Decrypts name.ext.hfe in place: result is name.ext; the .hfe file is removed.
static bool decryptFileWithKey(EVP_PKEY* privKey, const fs::path& inputPath) {
    if (inputPath.extension() != ".hfe") {
        std::cerr << "Expected a .hfe file: " << inputPath << "\n";
        return false;
    }
    fs::path outputPath = inputPath;
    outputPath.replace_extension();
    if (fs::exists(outputPath)) {
        std::cerr << "Refusing to overwrite existing file: " << outputPath << "\n";
        return false;
    }
    std::vector<unsigned char> package;
    if (!readFile(inputPath, package, MAX_FILE + 1024 * 1024)) return false;
    if (package.size() < HEADER_N + TAG_N ||
        !std::equal(MAGIC, MAGIC + 4, package.begin()) || package[4] != 1) {
        std::cerr << "Invalid or unsupported HFE1 file: " << inputPath << "\n";
        wipe(package); return false;
    }
    uint64_t cipherSize = getU64LE(package.data() + 8);
    uint32_t wrappedSize = getU32LE(package.data() + 16);
    if (cipherSize > MAX_FILE || wrappedSize == 0) {
        std::cerr << "Invalid HFE1 sizes: " << inputPath << "\n";
        wipe(package); return false;
    }
    uint64_t expected = HEADER_N + uint64_t(wrappedSize) + cipherSize + TAG_N;
    if (expected != package.size()) {
        std::cerr << "File size does not match HFE1 header: " << inputPath << "\n";
        wipe(package); return false;
    }
    size_t pos = HEADER_N;
    std::vector<unsigned char> header(package.begin(), package.begin() + HEADER_N);
    std::vector<unsigned char> wrapped(package.begin() + pos, package.begin() + pos + wrappedSize);
    pos += wrappedSize;
    std::vector<unsigned char> cipher(package.begin() + pos,
        package.begin() + pos + static_cast<size_t>(cipherSize));
    pos += static_cast<size_t>(cipherSize);
    std::array<unsigned char, TAG_N> tag{};
    std::copy(package.begin() + pos, package.end(), tag.begin());
    std::array<unsigned char, NONCE_N> nonce{};
    std::copy(package.begin() + 20, package.begin() + 32, nonce.begin());
    std::vector<unsigned char> aesKey;
    bool ok = rsaCrypt(false, privKey, wrapped, aesKey);
    if (!ok || aesKey.size() != KEY_N) {
        std::cerr << "Could not recover AES key; check the matching private key.\n";
        wipe(package); wipe(wrapped); wipe(cipher); wipe(aesKey); return false;
    }
    std::vector<unsigned char> aad = header;
    aad.insert(aad.end(), wrapped.begin(), wrapped.end());
    std::vector<unsigned char> plain;
    ok = aesGcm(false, aesKey.data(), nonce.data(), aad, cipher, tag.data(), plain);
    wipe(aesKey); wipe(package); wipe(wrapped); wipe(cipher); wipe(aad);
    if (!ok) { wipe(plain); return false; }
    if (plain.size() != cipherSize) {
        std::cerr << "Decrypted size does not match header.\n";
        wipe(plain); return false;
    }
    ok = writeAtomic(outputPath, plain, fileMode(inputPath));
    wipe(plain);
    if (!ok) return false;
    std::error_code rmEc;
    if (!fs::remove(inputPath, rmEc) || rmEc) {
        std::cerr << "Decrypted file written, but could not remove .hfe file: "
                  << inputPath << "\n";
        return false;
    }
    std::cout << "Decrypted in place: " << inputPath << " -> " << outputPath << "\n";
    return true;
}

static bool decryptFile(const fs::path& privPath, const fs::path& inputPath) {
    std::string pass = readPassword("Private-key password: ");
    EVP_PKEY* key = loadPrivateKey(privPath, pass);
    wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());
    if (!key) return false;
    bool ok = decryptFileWithKey(key, inputPath);
    EVP_PKEY_free(key);
    return ok;
}

static bool pathIsWithin(const fs::path& child, const fs::path& parent) {
    auto c = child.begin(), p = parent.begin();
    for (; p != parent.end(); ++p, ++c)
        if (c == child.end() || *c != *p) return false;
    return true;
}

static std::string askPath(const std::string& prompt) {
    std::cout << prompt;
    std::string value;
    std::getline(std::cin, value);
    while (!value.empty() && (value.front() == ' ' || value.front() == '\t'))
        value.erase(value.begin());
    while (!value.empty() && (value.back() == ' ' || value.back() == '\t'))
        value.pop_back();
    return value;
}

static bool prepareDirectory(const fs::path& dir, fs::path& root) {
    std::error_code ec;
    if (!fs::is_directory(dir, ec) || ec) {
        std::cerr << "Not a readable directory: " << dir << "\n"; return false;
    }
    root = fs::canonical(dir, ec);
    if (ec) { std::cerr << "Cannot resolve directory: " << ec.message() << "\n"; return false; }
    return true;
}

// Regular files only (symlinks skipped). wantHfe=true -> only *.hfe files;
// wantHfe=false -> only files that are not already .hfe. Our temp files are skipped.
static std::vector<fs::path> collectFiles(const fs::path& root, bool wantHfe) {
    std::vector<fs::path> files;
    std::error_code ec;
    fs::recursive_directory_iterator it(root, fs::directory_options::skip_permission_denied, ec), end;
    for (; it != end; it.increment(ec)) {
        if (ec) { std::cerr << "Traversal warning: " << ec.message() << "\n"; ec.clear(); continue; }
        auto status = it->symlink_status(ec);
        if (ec) { ec.clear(); continue; }
        if (fs::is_symlink(status)) { it.disable_recursion_pending(); continue; }
        if (!fs::is_regular_file(status)) continue;
        const fs::path& p = it->path();
        if (p.filename().string().rfind(".hfe_tmp_", 0) == 0) continue;
        bool isHfe = p.extension() == ".hfe";
        if (isHfe == wantHfe) files.push_back(p);
    }
    std::sort(files.begin(), files.end());
    return files;
}

static bool encryptDirectory(const fs::path& pubPath, const fs::path& inputDir) {
    fs::path root;
    if (!prepareDirectory(inputDir, root)) return false;

    // Never encrypt the key material itself.
    std::error_code ec;
    fs::path keyCanon = fs::weakly_canonical(pubPath, ec);
    if (!ec && pathIsWithin(keyCanon, root)) {
        std::cerr << "The key directory is inside the directory being encrypted. "
                     "Move the keys elsewhere first (the private key would be encrypted too).\n";
        return false;
    }
    fs::path privGuess = keyCanon.parent_path() / "private.pem";
    if (pathIsWithin(privGuess, root)) {
        std::cerr << "private.pem would be inside the target directory. Aborting.\n";
        return false;
    }

    auto files = collectFiles(root, false);
    if (files.empty()) { std::cout << "No files to encrypt.\n"; return true; }
    std::cout << "\nThis will encrypt " << files.size() << " file(s) IN PLACE under:\n  "
              << root << "\nEach original is replaced by an encrypted <name>.hfe file.\n"
              << "Type YES to continue: " << std::flush;
    std::string confirm; std::getline(std::cin, confirm);
    if (confirm != "YES") { std::cout << "Cancelled.\n"; return false; }

    size_t succeeded = 0, failed = 0;
    for (const auto& file : files) {
        std::cout << "\nEncrypting: " << fs::relative(file, root, ec) << "\n";
        if (encryptFile(pubPath, file)) ++succeeded; else ++failed;
    }
    std::cout << "\nDirectory encryption finished. Success: " << succeeded << ", failed: " << failed << "\n";
    return failed == 0;
}

static bool decryptDirectory(const fs::path& privPath, const fs::path& inputDir) {
    fs::path root;
    if (!prepareDirectory(inputDir, root)) return false;
    auto files = collectFiles(root, true);
    if (files.empty()) { std::cout << "No .hfe files found.\n"; return true; }

    std::string pass = readPassword("Private-key password (entered once): ");
    EVP_PKEY* key = loadPrivateKey(privPath, pass);
    wipe(reinterpret_cast<unsigned char*>(pass.data()), pass.size());
    if (!key) return false;

    size_t succeeded = 0, failed = 0;
    std::error_code ec;
    for (const auto& file : files) {
        std::cout << "\nDecrypting: " << fs::relative(file, root, ec) << "\n";
        if (decryptFileWithKey(key, file)) ++succeeded; else ++failed;
    }
    EVP_PKEY_free(key);
    std::cout << "\nDirectory decryption finished. Success: " << succeeded << ", failed: " << failed << "\n";
    return failed == 0;
}

static void showMenu() {
    std::cout << "\n============================================\n"
              << "   HYBRID FILE ENCRYPTION (HFE1) - IN PLACE\n"
              << "============================================\n"
             // << "  1. Generate RSA key pair\n"
             // << "  2. Encrypt a file (in place)\n"
             // << "  3. Decrypt a file (in place)\n"
             // << "  4. Encrypt a directory recursively (in place)\n"
              << "  5. Decrypt a directory recursively (in place)\n"
             // << "  6. About / security information\n"
             // << "  0. Exit\n"
             // << "--------------------------------------------\n"
              << "Select an option: " << std::flush;
}

int main() {
    if (OPENSSL_init_crypto(0, nullptr) != 1) {
        std::cerr << "OpenSSL initialization failed.\n"; return 1;
    }
    for (;;) {
        showMenu();
        std::string choice;
        if (!std::getline(std::cin, choice)) break;
        try {
            if (choice == "0") { std::cout << "Goodbye.\n"; break; }
            else if (choice == "1") {
			break;
                std::string dir = askPath("Key directory (for example ./hfe_keys): ");
                if (dir.empty()) std::cerr << "Directory cannot be empty.\n"; else keygen(dir);
            } else if (choice == "2") {
			break;
                std::string pub = askPath("Public key path: ");
                std::string input = askPath("File to encrypt: ");
                if (pub.empty() || input.empty()) std::cerr << "All paths are required.\n";
                else encryptFile(pub, input);
            } else if (choice == "3") {
			break;
                std::string priv = askPath("Private key path: ");
                std::string input = askPath("Encrypted .hfe file: ");
                if (priv.empty() || input.empty()) std::cerr << "All paths are required.\n";
                else decryptFile(priv, input);
            } else if (choice == "4") {
			break;
                std::string pub = askPath("Public key path: ");
                std::string input = askPath("Directory to encrypt recursively: ");
                if (pub.empty() || input.empty()) std::cerr << "All paths are required.\n";
                else encryptDirectory(pub, input);
            } else if (choice == "5") {
                std::string priv = askPath("Private key path: ");
                std::string input = askPath("Directory containing .hfe files: ");
                if (priv.empty() || input.empty()) std::cerr << "All paths are required.\n";
                else decryptDirectory(priv, input);
            } else if (choice == "6") {
			break;
                std::cout << "\nHFE1 hybrid file encryption (in place)\n"
                          << "- AES-256-GCM encrypts file contents.\n"
                          << "- RSA-3072 OAEP with SHA-256 wraps the AES key.\n"
                          << "- Private key is password-encrypted PKCS#8 PEM.\n"
                          << "- Maximum file size: 1 GiB (whole file is held in memory).\n"
                          << "- Files are replaced where they are: file -> file.hfe and back.\n"
                          << "- No output directory is created; subfolders are untouched in layout.\n"
                          << "- Writes are atomic (temp file + fsync + rename) before the original is removed.\n"
                          << "- The original is removed with a normal delete, not a secure wipe.\n"
                          << "- Symbolic links and non-regular files are skipped.\n"
                          << "- Existing files are never overwritten.\n"
                          << "- Keep your keys OUTSIDE any directory you encrypt.\n";
            } else std::cout << "Invalid option. Choose 0 through 6.\n";
        } catch (const std::exception& e) { std::cerr << "Error: " << e.what() << "\n"; }
        std::cout << "\nPress Enter to return to the menu...";
        std::string pause; std::getline(std::cin, pause);
    }
    return 0;
}
