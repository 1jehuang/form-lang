"""Run the real wl_shm fixture over a filesystem UNIX stream.

Inherited tests exercise native success, wrong-pixel rejection and native vs
KVM/TCG with the original ELF dependency bindings and subprocess deadlines.
"""
import unittest

import test_wayland


TRANSPORT = r'''
#include <stdlib.h>
#include <sys/un.h>
int main(void) {
    int status;
    struct sockaddr_un addr = {.sun_family = AF_UNIX};
    // The native harness sets XDG_RUNTIME_DIR to its private working directory.
    // The guest runs with no environment and a fresh private /tmp.
    strcpy(addr.sun_path, getenv("XDG_RUNTIME_DIR") ? "./wl-test" : "/tmp/wl-test");
    int listener_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    CHECK(listener_fd >= 0);
    CHECK(!bind(listener_fd, (struct sockaddr *)&addr, sizeof addr));
    CHECK(!listen(listener_fd, 1));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        CHECK(!close(listener_fd));
        int fd = socket(AF_UNIX, SOCK_STREAM, 0);
        CHECK(fd >= 0 && !connect(fd, (struct sockaddr *)&addr, sizeof addr));
        client(fd);
        _exit(0);
    }
    int accepted = accept(listener_fd, NULL, NULL);
    CHECK(accepted >= 0 && !close(listener_fd));
    CHECK(!unlink(addr.sun_path));
'''


class WaylandPath(test_wayland.Wayland):
    def build(self, source=test_wayland.PROBE):
        # Preserve the inherited negative test's modified server pixel too.
        start = source.index('int main(void) {')
        end = source.index('    struct wl_display *d = wl_display_create();', start)
        source = source[:start] + TRANSPORT + source[end:]
        self.assertIn('wl_client_create(d, pair[0])', source)
        super().build(source.replace('wl_client_create(d, pair[0])',
                                     'wl_client_create(d, accepted)'))


if __name__ == '__main__':
    unittest.main()
