/* Usage: workload ROUND_TRIPS. No clock or affinity assumptions. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* Measurement harnesses may supply hooks with -include HEADER. */
#ifndef IPC_BEGIN
#define IPC_BEGIN() ((void)0)
#endif
#ifndef IPC_END
#define IPC_END() ((void)0)
#endif

static ssize_t receive(int fd, unsigned char *byte) {
    ssize_t n;
    do { n = read(fd, byte, 1); } while (n < 0 && errno == EINTR);
    return n;
}

static int send_byte(int fd, unsigned char byte) {
    ssize_t n;
    do { n = write(fd, &byte, 1); } while (n < 0 && errno == EINTR);
    return n == 1;
}

enum { READY = 0xa5 };

static int responder(int request, int reply) {
    unsigned char byte;
    ssize_t n;
    if (!send_byte(reply, READY)) return 1;
    while ((n = receive(request, &byte)) == 1) {
        if (!send_byte(reply, byte)) return 1;
    }
    return n != 0; /* EOF from the initiator ends the service loop. */
}

static int round_trips(int request, int reply, uintmax_t count) {
    for (uintmax_t i = 0; i < count; ++i) {
        unsigned char sent = (unsigned char)i, echoed;
        if (!send_byte(request, sent) || receive(reply, &echoed) != 1 ||
            echoed != sent) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2 || !*argv[1] || argv[1][strspn(argv[1], "0123456789")]) {
        fputs("usage: workload ROUND_TRIPS (unsigned decimal)\n", stderr);
        return 2;
    }
    errno = 0;
    uintmax_t count = strtoumax(argv[1], NULL, 10);
    if (errno == ERANGE) { perror("ROUND_TRIPS"); return 2; }

    /* Report broken peers as ordinary I/O failures. */
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) { perror("signal"); return 1; }
    int request[2], reply[2];
    if (pipe(request) || pipe(reply)) { perror("pipe"); return 1; }
    pid_t child = fork();
    if (child < 0) { perror("fork"); return 1; }
    if (child == 0) {
        close(request[1]);
        close(reply[0]);
        _exit(responder(request[0], reply[1]));
    }
    close(request[0]);
    close(reply[1]);
    unsigned char ready;
    int ok = receive(reply[0], &ready) == 1 && ready == READY;
    /* Only the following call belongs to the conceptual workload interval. */
    if (ok) {
        IPC_BEGIN();
        ok = round_trips(request[1], reply[0], count);
        IPC_END();
    }
    close(request[1]);
    close(reply[0]);
    int status;
    pid_t result;
    do { result = waitpid(child, &status, 0); } while (result < 0 && errno == EINTR);
    if (result < 0) { perror("waitpid"); return 1; }
    if (!ok || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fputs("pipe round-trip protocol failed\n", stderr);
        return 1;
    }
    return 0;
}
