/* Guest-only test application. Never changes the calling process's identity. */
#define _GNU_SOURCE
#include <errno.h>
#include <pwd.h>
#include <security/pam_appl.h>
#include <security/pam_misc.h>
#include <stdio.h>
#include <string.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#define NAME "fixture"
#define HOME "/home/" NAME
#define SHELL "/usr/bin/bash"

/* Match the requested user, PAM's current user and the actual guest IDs. */
static int fixed_user(pam_handle_t *pamh) {
    const void *user;
    uid_t r, e, s;
    gid_t gr, ge, gs;
    if (pam_get_item(pamh, PAM_USER, &user) != PAM_SUCCESS || !user || strcmp(user, NAME))
        return 0;
    struct passwd *pw = getpwnam(NAME);
    if (!pw || !pw->pw_name || !pw->pw_dir || !pw->pw_shell) return 0;
    return !strcmp(pw->pw_name, NAME) && !strcmp(pw->pw_dir, HOME) &&
           !strcmp(pw->pw_shell, SHELL) && pw->pw_uid == 1000 && pw->pw_gid == 1000 &&
           !getresuid(&r, &e, &s) && r == pw->pw_uid && e == r && s == r &&
           !getresgid(&gr, &ge, &gs) && gr == pw->pw_gid && ge == gr && gs == gr &&
           getgroups(0, NULL) == 0;
}

static int shell(void) {
    pid_t child = fork();
    if (child == -1) return 0;
    if (child == 0) {
        char *args[] = { "-bash", "-i", NULL };
        char *env[] = { "HOME=" HOME, "USER=" NAME, "LOGNAME=" NAME,
                        "SHELL=" SHELL, "PATH=/usr/bin", "TERM=dumb", "LC_ALL=C", NULL };
        if (!chdir(HOME)) execve(SHELL, args, env);
        _exit(126);
    }
    int status;
    pid_t result;
    do result = waitpid(child, &status, 0); while (result < 0 && errno == EINTR);
    return result == child && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

int main(void) {
    /* Refuse accidental native execution before any PAM or NSS operation. */
    struct utsname host;
    if (uname(&host) || strcmp(host.version, "Form Kernel")) return 2;
    const char *tty = ttyname(STDIN_FILENO);
    if (!tty || strncmp(tty, "/dev/pts/", 9) || !isatty(1) || !isatty(2)) return 2;
    char user[32];
    fputs("login: ", stdout);
    if (fflush(stdout) || !fgets(user, sizeof user, stdin) || strcmp(user, NAME "\n")) return 1;
    user[strlen(NAME)] = '\0';
    const struct pam_conv conv = { misc_conv, NULL };
    pam_handle_t *pamh = NULL;
    int rc = pam_start("form-session", user, &conv, &pamh);
    if (rc != PAM_SUCCESS) return 2;
    int credentials = 0, opened = 0;
    const char *step = "tty";
    if ((rc = pam_set_item(pamh, PAM_TTY, tty)) != PAM_SUCCESS) goto done;
    step = "identity";
    if (!fixed_user(pamh)) { rc = PAM_USER_UNKNOWN; goto done; }
    step = "auth";
    if ((rc = pam_authenticate(pamh, PAM_DISALLOW_NULL_AUTHTOK)) != PAM_SUCCESS) goto done;
    step = "identity";
    if (!fixed_user(pamh)) { rc = PAM_USER_UNKNOWN; goto done; }
    step = "account";
    if ((rc = pam_acct_mgmt(pamh, 0)) != PAM_SUCCESS) goto done;
    step = "credentials";
    if ((rc = pam_setcred(pamh, PAM_ESTABLISH_CRED)) != PAM_SUCCESS) goto done;
    credentials = 1;
    step = "open";
    if ((rc = pam_open_session(pamh, 0)) != PAM_SUCCESS) goto done;
    opened = 1;
    step = "identity";
    if (!fixed_user(pamh)) { rc = PAM_USER_UNKNOWN; goto done; }
    step = "shell";
    if (!shell()) rc = PAM_SESSION_ERR;
done:
    if (opened && pam_close_session(pamh, 0) != PAM_SUCCESS) {
        step = "close";
        rc = PAM_SESSION_ERR;
    }
    if (credentials && pam_setcred(pamh, PAM_DELETE_CRED) != PAM_SUCCESS) {
        step = "cleanup";
        rc = PAM_CRED_ERR;
    }
    if (pam_end(pamh, rc) != PAM_SUCCESS) return 2;
    if (rc != PAM_SUCCESS) {
        printf("refused %s (%d)\n", step, rc);
        return 1;
    }
    return 0;
}
