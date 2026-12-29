# Arch PAM session on Form KVM

The guest can authenticate a disposable user and run an interactive login
shell **at its existing UID and GID**. Stock Arch `/usr/bin/login` also
opens and closes a session in a separate guest already running as UID/GID
0. Neither test switches identities or uses the installed account database.

From the checkout, as an unprivileged user on x86-64 Arch with KVM access:

```sh
python3 scripts/kernel/test_pam_session.py
python3 scripts/kernel/test_setgroups.py -v
```

The test uses the existing `.lake/serverless/form-kernel`, one vCPU and
512 MiB per boot. It needs Python, a C compiler, binutils, cpio, pacman,
OpenSSL, Bash, coreutils, util-linux and Linux-PAM with headers. It neither
builds the kernel nor installs packages. The observations below used Arch
util-linux 2.42.4-1 and pam 1.7.3-1. Changes in prompts, PAM results or
the stock session transcript cause a test failure for review.

## What runs

The harness creates private `newc` images containing public package-owned
ELFs, generated configuration and one synthetic `fixture` account. It
checks package ownership, uses `readelf` for dependencies and strips set-ID
bits, including those on `unix_chkpwd`. The guest receives a fresh random
password through a pipe, not the caller's input, argv, environment or an
image file. Only its hash goes into the generated shadow entry. No host
account database, PAM policy, home, logs, display or network is bound.
Neither login application runs on the host.

In the ordinary guest, util-linux `script` allocates a PTY for the test
client [pam_session.c](../scripts/kernel/pam_session.c). The client checks
the requested name, PAM user, passwd entry, real/effective/saved UID and
GID (all 1000), and an empty supplementary group list. It never changes
identity. The generated PAM service requires `pam_unix.so` for password,
account and session checks. After each successful check, `pam_exec.so`
runs `printenv PAM_TYPE` without exposing the authentication token.

The test requires the `auth`, `account` and `open_session` callbacks before
typing commands into the shell. It verifies Bash's `login_shell` setting,
the following output from `id`, `tty` and `pwd`, then `logout`, the actual
`close_session` callback, credential cleanup, PTY EOF and successful exit:

```text
uid=1000(fixture) gid=1000(fixture) groups=1000(fixture)
/dev/pts/0
/home/fixture
```

Separate boots must refuse a mismatched UID, mismatched GID, locked
password entry, expired account and a PAM policy denying session open.
Another boot makes the PAM close hook fail after a successful shell. The
client must return failure rather than hide that error behind the shell's
exit code. The harness checks the exact stage and exit status in every case.
This exercises one fixed identity with a minimal policy. It
does not provide multi-user isolation, a display manager or a desktop login.

## Stock login at a fixed guest identity

Only the separate stock control uses `--root`, selecting UID/GID 0 inside
the disposable VM. Its image contains `/usr/bin/login` instead of the test
client. After password and account checks, the test requires exactly one
successful `setgroups(0, NULL)` in the syscall trace, then the session-open
callback, a login shell, `id` showing UID/GID 0 as `fixture`, the PTY,
home directory, logout and a successful exit. It reconstructs the complete
console transcript across traced writes. Since the login parent cannot
report close on that PTY, a second `pam_exec` observer must independently
record exactly `open_session` then `close_session` under the guest's `/run`.

The [Form identity implementation](../scripts/kernel/Identity.form) accepts
only an empty list for the existing image owner 0. The operation is a no-op:
it never reads the list or grants a capability. The separate guest probes
check nonempty and negative counts and non-root callers still get `EPERM`.
This does not authorize logging in to an actual Arch user account.
