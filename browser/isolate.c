/* The renderer is a fresh process per document. Install after the fixed
 * font files are loaded, before reading the first byte of page content.
 * No open, socket, clone, exec, inherited display or profile capability. */
#include "browser.h"
#include <errno.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>

#define LOAD(field) BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, field))
#define EQUAL(val, yes, no) BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, val, yes, no)
#define ALLOW BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)
#define DENY BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS)
#define PERMIT(n) EQUAL(SYS_##n, 0, 1), ALLOW
#define PORT(n, fd) EQUAL(SYS_##n, 0, 4), LOAD(args[0]), EQUAL(fd, 0, 1), ALLOW, DENY

bool restrict_renderer(bool *limited) {
    static struct sock_filter rules[] = {
        LOAD(arch), EQUAL(AUDIT_ARCH_X86_64, 1, 0), DENY,
        LOAD(nr), PORT(read, 0), PORT(write, 1),
        PERMIT(exit), PERMIT(exit_group), PERMIT(rt_sigreturn),
        PERMIT(brk), PERMIT(munmap), PERMIT(mremap), PERMIT(madvise),
        PERMIT(futex), PERMIT(clock_gettime),
        EQUAL(SYS_mmap, 1, 0), DENY,
        LOAD(args[2]), BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, PROT_EXEC, 0, 1), DENY,
        LOAD(args[3]), BPF_JUMP(BPF_JMP | BPF_JSET | BPF_K, MAP_ANONYMOUS, 0, 1), ALLOW, DENY
    };
    struct sock_fprog policy = { sizeof(rules)/sizeof(*rules), rules };
    struct rlimit address = {384u << 20, 384u << 20}, zero = {0, 0};
    /* Form Kernel rejects finite RLIMIT_AS with EOPNOTSUPP. Local guest
     * images have an external RAM ceiling. Never take the web path there. */
    *limited = setrlimit(RLIMIT_AS, &address) == 0;
    if (!*limited && errno != EOPNOTSUPP) return false;
    if (setrlimit(RLIMIT_CORE, &zero)) return false;
    return prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0 &&
           prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &policy, 0, 0) == 0;
}
