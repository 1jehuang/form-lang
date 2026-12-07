/* Only this launcher remains privileged. The workload never runs as PID 1. */
#define _GNU_SOURCE
#include <errno.h>
#include <grp.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <sys/reboot.h>
#include <sys/wait.h>
#include <unistd.h>
extern int workload_main(int, char **);
extern int isolation_main(void);
int main(void) {
    pid_t child = fork();
    if (!child) {
        char *argv[] = {"workload", ROUND_TRIPS, NULL};
        if (setgroups(0, NULL) || setgid(65534) || setuid(65534) ||
            prctl(PR_SET_NO_NEW_PRIVS, 1, 0L, 0L, 0L)) _exit(3);
        if (isolation_main()) _exit(4);
        int rc = workload_main(2, argv);
        fflush(NULL);
        _exit(rc);
    }
    int status, rc = 1;
    if (child > 0) {
        pid_t got;
        do { got = waitpid(child, &status, 0); } while (got < 0 && errno == EINTR);
        if (got == child && WIFEXITED(status)) rc = WEXITSTATUS(status);
    }
    printf("IPC_RESULT rounds=%s status=%d\n", ROUND_TRIPS, rc);
    fflush(NULL);
    reboot(RB_POWER_OFF);
    for (;;) pause();
}
