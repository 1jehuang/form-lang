/* Host only. The renderer receives bytes, never a directory or socket. */
#include "browser.h"
#include <arpa/inet.h>
#include <curl/curl.h>
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

#define PAGE_CAP (8u * INPUT_CAP)
#define REQUEST_CAP 24u
#define REDIRECT_CAP 3u

typedef struct {
    Access *access;
    Buffer body;
    size_t limit;
    bool overflow;
} Download;

static bool cancelled(Access *access) {
    return access->cancel && atomic_load(access->cancel);
}

/* Charge decoded bytes even for rejected responses and redirect bodies. */
static size_t store(char *data, size_t size, size_t count, void *opaque) {
    Download *d = opaque;
    size_t n = size * count, left = PAGE_CAP - d->access->bytes;
    d->access->bytes += n < left ? n : left;
    if (n > d->limit - d->body.len) {
        d->overflow = true;
        return 0;
    }
    memcpy(d->body.data + d->body.len, data, n);
    d->body.len += n;
    return n;
}

static bool allowed_name(const char *name, unsigned kind) {
    const char *ext = strrchr(name, '.');
    if (!ext) return false;
    if (kind == OPEN) return !strcasecmp(ext, ".html") || !strcasecmp(ext, ".htm");
    if (kind == STYLESHEET) return !strcasecmp(ext, ".css");
    return !strcasecmp(ext, ".png") || !strcasecmp(ext, ".jpeg") || !strcasecmp(ext, ".jpg") ||
           !strcasecmp(ext, ".webp") || !strcasecmp(ext, ".svg");
}

static const char *local_file(Download *d, const char *url, unsigned kind) {
    char path[URL_CAP];
    size_t n = strcspn(url + 1, "?#");
    memcpy(path, url + 1, n);
    path[n] = 0;
    if (d->access->bundled) {
        /* Neither extra files in the build directory nor a new extension
         * supported by the desktop loader become readable by the phone. */
        static const char *const allowed[] = {"index.html", "guide.html", "workshop.html",
            "sighting.html", "card.html", "reader.css", "mark.png"};
        size_t i = 0;
        while (i < sizeof allowed / sizeof *allowed && strcmp(path, allowed[i])) ++i;
        if (i == sizeof allowed / sizeof *allowed) return "Not a bundled page";
    }

    /* O_NOFOLLOW applies only to the last component of each openat. */
    int root = d->access->root, dir = root;
    char *name = path, *slash;
    while ((slash = strchr(name, '/'))) {
        *slash = 0;
        int sub = -1;
        if (*name && strcmp(name, ".") && strcmp(name, ".."))
            sub = openat(dir, name, O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC | O_RDONLY);
        if (dir != root) close(dir);
        if (sub < 0) return "Invalid or inaccessible local directory";
        dir = sub;
        name = slash + 1;
    }
    if (!*name && kind == OPEN) name = "index.html";
    struct stat st;
    int fd = -1;
    bool allowed = allowed_name(name, kind);
    if (allowed && !fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) && S_ISREG(st.st_mode))
        fd = openat(dir, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_NOCTTY | O_CLOEXEC);
    if (dir != root) close(dir);
    if (!allowed) return "Unsupported local file type";
    if (fd < 0) return "Cannot open local file";

    const char *error = NULL;
    if (fstat(fd, &st) || !S_ISREG(st.st_mode)) error = "Not a regular file";
    else if ((uintmax_t)st.st_size > d->limit) error = "Local file exceeds size limit";
    char block[16384];
    while (!error && !cancelled(d->access)) {
        ssize_t got = read(fd, block, sizeof(block));
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) error = "Cannot read local file";
        if (got <= 0 || !store(block, 1, (size_t)got, d)) break;
    }
    close(fd);
    return error;
}

static bool https_url(const char *url) {
    if (strncmp(url, "https://", 8)) return false;
    const char *host = url + 8;
    size_t n = strspn(host, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-");
    return n && (host[n] == '/' || !strncmp(host + n, ":443/", 5));
}

/* Test the actual socket destination, not an earlier DNS answer. */
static bool public_ip(uint32_t ip) {
    unsigned a = ip >> 24, b = (ip >> 16) & 255, c = (ip >> 8) & 255;
    switch (a) {
    case 0: case 10: case 127: return false;
    case 100: return b < 64 || b > 127;
    case 169: return b != 254;
    case 172: return b < 16 || b > 31;
    case 192: return b != 168 && !(b == 0 && (c == 0 || c == 2)) && !(b == 88 && c == 99);
    case 198: return b != 18 && b != 19 && !(b == 51 && c == 100);
    case 203: return !(b == 0 && c == 113);
    default: return a < 224;
    }
}

static curl_socket_t open_public(void *opaque, curlsocktype purpose, struct curl_sockaddr *addr) {
    (void)opaque;
    struct sockaddr_in peer;
    int type = addr->socktype & ~(SOCK_CLOEXEC | SOCK_NONBLOCK);
    if (purpose != CURLSOCKTYPE_IPCXN || addr->family != AF_INET ||
        type != SOCK_STREAM || addr->addrlen != sizeof(peer)) return CURL_SOCKET_BAD;
    memcpy(&peer, &addr->addr, sizeof(peer));
    if (peer.sin_family != AF_INET || ntohs(peer.sin_port) != 443 ||
        !public_ip(ntohl(peer.sin_addr.s_addr))) return CURL_SOCKET_BAD;
    return socket(AF_INET, addr->socktype | SOCK_CLOEXEC, addr->protocol);
}

static int progress(void *opaque, curl_off_t total, curl_off_t got, curl_off_t up, curl_off_t sent) {
    (void)total; (void)got; (void)up; (void)sent;
    return cancelled(opaque);
}

static CURLcode transfer(CURL *curl, const char *url, Download *d) {
    /* Never continue with a security option silently ignored. */
#define SET(opt, value) do { \
    CURLcode rc = curl_easy_setopt(curl, CURLOPT_##opt, value); \
    if (rc != CURLE_OK) return rc; \
} while (0)
    SET(URL, url);
    SET(USERAGENT, "FormBrowser/experimental (+https://jcode.sh/form-lang)");
    SET(PROTOCOLS_STR, "https");
    SET(DISALLOW_USERNAME_IN_URL, 1L);
    SET(PROXY, "");
    SET(NETRC, (long)CURL_NETRC_IGNORED);
    SET(HTTPAUTH, CURLAUTH_NONE);
    SET(FOLLOWLOCATION, 0L);
    SET(SSL_VERIFYPEER, 1L);
    SET(SSL_VERIFYHOST, 2L);
    SET(IPRESOLVE, CURL_IPRESOLVE_V4);
    SET(OPENSOCKETFUNCTION, open_public);
    SET(NOSIGNAL, 1L);
    SET(CONNECTTIMEOUT_MS, 3000L);
    SET(TIMEOUT_MS, 8000L);
    SET(NOPROGRESS, 0L);
    SET(XFERINFOFUNCTION, progress);
    SET(XFERINFODATA, d->access);
    SET(ACCEPT_ENCODING, "");
    SET(MAXFILESIZE_LARGE, (curl_off_t)d->limit);
    SET(WRITEFUNCTION, store);
    SET(WRITEDATA, d);
#undef SET
    return curl_easy_perform(curl);
}

static bool media_type(const char *value, const char *wanted) {
    size_t n = strlen(wanted);
    if (strncasecmp(value, wanted, n)) return false;
    value += n;
    value += strspn(value, " \t");
    return !*value || *value == ';';
}

static bool allowed_type(const char *type, unsigned kind) {
    if (kind == OPEN) return media_type(type, "text/html");
    if (kind == STYLESHEET) return media_type(type, "text/css");
    return media_type(type, "image/png") || media_type(type, "image/jpeg") ||
           media_type(type, "image/webp") || media_type(type, "image/svg+xml");
}

static const char *response(CURL *curl, unsigned kind, const char *url, char *next,
                            bool same_origin, Access *access) {
    long status = 0;
    struct curl_header *header;
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &status);
    if (status == 301 || status == 302 || status == 303 || status == 307 || status == 308) {
        if (curl_easy_header(curl, "Location", 0, CURLH_HEADER, -1, &header) != CURLHE_OK ||
            header->amount != 1 || !*header->value || strlen(header->value) >= URL_CAP ||
            !brResolve(W(url), W(header->value), W(next)) || !https_url(next))
            return "Invalid HTTPS redirect";
        if (same_origin && !brOrigin(W(url), W(next))) return "Cross-origin redirect blocked";
    } else {
        if (status != 200) {
            /* Report only the document's code, never an asset failure or
             * server-supplied reason, headers or error document. */
            if (kind == OPEN && status >= 100 && status <= 599) access->http_failure = status;
            return "Unsuccessful HTTP response";
        }
        if (curl_easy_header(curl, "Content-Type", 0, CURLH_HEADER, -1, &header) != CURLHE_OK ||
            header->amount != 1 || !allowed_type(header->value, kind))
            return "Unsupported HTTP content type";
    }
    return NULL;
}

static const char *fetch(Download *d, char *url, unsigned kind) {
    Access *access = d->access;
    if (kind != OPEN && kind != STYLESHEET && kind != IMAGE) return "Unknown resource kind";
    if (strnlen(url, URL_CAP) == URL_CAP) return "URL too long";
    bool local = *url == '/';
    if (local && access->root < 0) return "Local files unavailable";
    if (!local && !https_url(url)) return "Only rooted files and HTTPS on port 443 are allowed";
    if (!local && !access->online) return "Network access disabled";

    char current[URL_CAP];
    strcpy(current, url);
    /* Bind every hop of a GET query, including reloads and history visits,
     * even if an intermediate redirect strips the query. */
    bool same_origin = kind != OPEN;
    d->limit = kind == OPEN ? INPUT_CAP : ASSET_CAP;
    for (unsigned hop = 0; ; hop++) {
        if (cancelled(access)) return "Request cancelled";
        if (access->requests >= REQUEST_CAP) return "Page request limit reached";
        if (access->bytes >= PAGE_CAP) return "Page byte limit reached";
        if (d->limit > PAGE_CAP - access->bytes) d->limit = PAGE_CAP - access->bytes;
        if (!d->body.data) d->body.data = malloc(d->limit + 1);
        if (!d->body.data) return "Out of memory";
        d->body.len = 0;
        access->requests++;

        char next[URL_CAP] = {0};
        const char *error;
        if (local) {
            error = local_file(d, current, kind);
        } else {
            /* Fresh handle per hop: no shared connections, auth state or cookies. */
            CURL *curl = curl_easy_init();
            if (!curl) return "Cannot initialize HTTPS";
            CURLcode rc = transfer(curl, current, d);
            if (current[strcspn(current, "?#")] == '?') same_origin = true;
            error = rc == CURLE_OK ? response(curl, kind, current, next, same_origin, access)
                                  : curl_easy_strerror(rc);
            curl_easy_cleanup(curl);
        }
        if (cancelled(access)) return "Request cancelled";
        if (d->overflow) return "Resource exceeds size limit";
        if (error) return error;
        if (!*next) break;
        if (hop >= REDIRECT_CAP) return "Too many redirects";
        strcpy(current, next);
    }
    if (kind != IMAGE && memchr(d->body.data, 0, d->body.len)) return "NUL in text resource";
    d->body.data[d->body.len] = 0;
    if (strcmp(url, current)) strcpy(url, current);
    return NULL;
}

Buffer resource(Access *access, char *url, unsigned kind, char *error) {
    Download d = {.access = access};
    const char *issue = fetch(&d, url, kind);
    if (issue) {
        free(d.body.data);
        label(error, MAX_TITLE, issue);
        return (Buffer){0};
    }
    error[0] = 0;
    return d.body;
}
