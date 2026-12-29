/* Linked only by test_https.py. Replace connection setup, not TLS or HTTP. */
#include <curl/curl.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Unexpected requests must fail the test even when the browser would quietly
 * fall back to alt text or default styles on a transport error. */
#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "HTTPS fixture failed: %s\n", #test); exit(99); \
} } while (0)

static int next_socket(void) {
    static char *next;
    if (!next) {
        next = getenv("HTTPS_FIXTURE_FDS");
        /* Do not let unused connections cross exec into a renderer. */
        for (char *p = next; p && *p;) {
            int fd = strtol(p, &p, 10);
            CHECK(fd > 2 && fcntl(fd, F_SETFD, FD_CLOEXEC) == 0);
        }
    }
    CHECK(next && *next);
    return strtol(next, &next, 10);
}

static curl_socket_t take_socket(void *data, curlsocktype type, struct curl_sockaddr *addr) {
    (void)addr;
    int *fd = data;
    CHECK(type == CURLSOCKTYPE_IPCXN && *fd >= 0);
    int result = *fd;
    *fd = -1;
    return result;
}

static int connected(void *data, curl_socket_t fd, curlsocktype type) {
    (void)data; (void)fd; (void)type;
    return CURL_SOCKOPT_ALREADY_CONNECTED;
}

CURLcode __real_curl_easy_perform(CURL *curl);

CURLcode __wrap_curl_easy_perform(CURL *curl) {
    const char origin[] = "https://reader.test/";
    char *url = NULL;
    CHECK(curl_easy_getinfo(curl, CURLINFO_EFFECTIVE_URL, &url) == CURLE_OK);
    CHECK(url && !strncmp(url, origin, sizeof origin - 1));
    int fd = next_socket();
    /* Keep DNS offline even if a libcurl-level redirect were enabled by mistake. */
    struct curl_slist *hosts = curl_slist_append(NULL, "reader.test:443:192.0.2.1");
    CHECK(hosts && curl_slist_append(hosts, "other.test:443:192.0.2.2"));
    CHECK(curl_easy_setopt(curl, CURLOPT_RESOLVE, hosts) == CURLE_OK);
    CHECK(curl_easy_setopt(curl, CURLOPT_OPENSOCKETFUNCTION, take_socket) == CURLE_OK);
    CHECK(curl_easy_setopt(curl, CURLOPT_OPENSOCKETDATA, &fd) == CURLE_OK);
    CHECK(curl_easy_setopt(curl, CURLOPT_SOCKOPTFUNCTION, connected) == CURLE_OK);
    CHECK(curl_easy_setopt(curl, CURLOPT_CAINFO, getenv("HTTPS_FIXTURE_CA")) == CURLE_OK);
    CURLcode rc = __real_curl_easy_perform(curl);
    if (fd >= 0) close(fd);
    curl_slist_free_all(hosts);
    return rc;
}
