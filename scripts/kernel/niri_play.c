/* Guest-only raw PCM sender. No device files, container parsers or host paths. */
#include "niri_audio.h"
#include <fcntl.h>
#include <poll.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 2) {
        fputs("Usage: play FILE.raw (48 kHz stereo s16le, up to 60 seconds)\n", stderr);
        return 64;
    }
    int file = open(argv[1], O_RDONLY | O_NONBLOCK | O_NOCTTY | O_NOFOLLOW);
    struct stat st;
    if (file < 0 || fstat(file, &st) || !S_ISREG(st.st_mode) || st.st_size <= 0 ||
        st.st_size > 60 * 48000 * PCM_FRAME || st.st_size % PCM_FRAME) {
        fputs("play: expected a nonempty regular file of complete stereo frames (max 60 seconds)\n", stderr);
        return 1;
    }
    int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
    if (fd < 0 || connect(fd, (const struct sockaddr *)&pcm_address, sizeof pcm_address)) {
        fputs("play: guest playback unavailable\n", stderr);
        return 1;
    }
    /* The probe paces the bounded datagram queue. Never chase a growing file. */
    struct pollfd out = {fd, POLLOUT, 0};
    unsigned char data[PCM_BLOCK];
    for (off_t left = st.st_size; left > 0;) {
        ssize_t n = left < PCM_BLOCK ? left : PCM_BLOCK;
        if (read(file, data, n) != n || poll(&out, 1, 2000) != 1 ||
            !(out.revents & POLLOUT) || write(fd, data, n) != n) {
            fputs("play: short read or playback stalled\n", stderr);
            return 1;
        }
        left -= n;
    }
    return 0;
}
