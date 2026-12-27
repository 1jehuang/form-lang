/* Disposable guest only. The shell supplies umask 022. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

int main(void)
{
    unsigned char token[33], data[33];
    struct stat file, name;
    const char report[] = "/persist/report";
    const char ok[] = "FORM TMPFILE OK\n";

    int source = open("/token", O_RDONLY);
    if (source < 0) return 1;
    if (read(source, token, sizeof token) != 33) return 2;
    if (close(source)) return 3;

    int fd = open("/persist", O_TMPFILE | O_RDWR, 0666);
    if (fd < 0) return 4;
    if (fstat(fd, &file)) return 5;
    if (file.st_mode != (S_IFREG | 0644)) return 6;
    if (file.st_nlink != 0) return 7;
    if (write(fd, token, sizeof token) != 33) return 8;
    if (lseek(fd, 0, SEEK_SET) != 0) return 9;
    if (read(fd, data, sizeof data) != 33) return 10;
    if (memcmp(data, token, sizeof data)) return 11;

    if (linkat(fd, "", AT_FDCWD, "/persist/marker", AT_EMPTY_PATH) != -1) return 12;
    if (errno != EEXIST) return 13;
    if (linkat(fd, "", AT_FDCWD, report, AT_EMPTY_PATH)) return 14;
    if (fstat(fd, &file)) return 15;
    if (stat(report, &name)) return 16;
    if (file.st_ino != name.st_ino) return 17;
    if (file.st_dev != name.st_dev) return 18;
    if (file.st_nlink != 1) return 19;
    if (name.st_nlink != 1) return 20;
    if (file.st_size != 33) return 21;
    if (name.st_size != 33) return 22;
    if (file.st_mode != (S_IFREG | 0644)) return 23;
    if (name.st_mode != (S_IFREG | 0644)) return 24;

    int saved = open(report, O_RDONLY);
    if (saved < 0) return 25;
    memset(data, 0, sizeof data);
    if (read(saved, data, sizeof data) != 33) return 26;
    if (memcmp(data, token, sizeof data)) return 27;
    if (close(saved)) return 28;
    if (close(fd)) return 29;

    int discard = open("/persist", O_TMPFILE | O_RDWR | O_EXCL, 0600);
    if (discard < 0) return 30;
    if (write(discard, "discard", 7) != 7) return 31;
    if (fstat(discard, &file)) return 32;
    if (file.st_nlink != 0) return 33;
    if (close(discard)) return 34;
    if (write(STDOUT_FILENO, ok, sizeof ok - 1) != sizeof ok - 1) return 35;
    return 0;
}
