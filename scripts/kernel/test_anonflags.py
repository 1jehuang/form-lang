"""Anonymous regular file status is shared, but close-on-exec is per slot."""
import unittest

import test_flagcontrol


class AnonFlags(test_flagcontrol.FlagControl):
    expected = b'anon flags ok\n'
    mutations = (
        ('fdInstall_scan', 'SlotFlow', 'FlagInstallChecked', '0x579c03', '0x179c03'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0xffa863fc', '0xffe863fc'),
        ('fdControl', 'FdFlow', 'FlagControlChecked', '0xfffbf3ff', '0xffbbf3ff'),
    )
    probe = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
int main(void) {
    for (int i = 0; i < 2; i++) {
        int flags = O_TMPFILE | O_CLOEXEC | (i ? O_WRONLY : O_RDWR | O_EXCL);
        int base = i ? 0x418001 : 0x418002;  // Includes kernel O_LARGEFILE.
        int fd = open("/tmp", flags, 0600);
        CHECK(fd >= 0 && fcntl(fd, F_GETFL) == base);
        int copy = dup(fd);
        CHECK(copy >= 0 && fcntl(copy, F_GETFD) == 0);
        CHECK(fcntl(fd, F_GETFD) == FD_CLOEXEC);
        CHECK(fcntl(copy, F_GETFL) == base);
        CHECK(!fcntl(copy, F_SETFL, fcntl(fd, F_GETFL)));
        CHECK(fcntl(fd, F_GETFL) == base);
        CHECK(!fcntl(fd, F_SETFL, O_APPEND | O_NONBLOCK));
        CHECK(fcntl(copy, F_GETFL) == (base | O_APPEND | O_NONBLOCK));
        CHECK(!fcntl(copy, F_SETFL, 0));
        CHECK(fcntl(fd, F_GETFL) == base);
        CHECK(!close(copy) && !close(fd));
    }
    puts("anon flags ok");
    return 0;
}
'''


if __name__ == '__main__':
    unittest.main()
