# Form kernel socket activation (review template only)

Development evidence, not an installation or production approval. The
[serverless release blockers](../../docs/SERVERLESS.md) still apply.

## One test, from the repository root

```sh
python3 -B scripts/formservice/test.py
```

Use an unprivileged Linux user, a trusted checkout with the matching prebuilt
`.lake/serverless/paired.elf` and `.lake/build/bin/formcheck`, `/usr/bin/python3`, QEMU TCG, prlimit and recent systemd
tools (tested with 262). No builds, service manager calls or installation
are required. The temporary directory path must fit a UNIX socket name.
`test.py` copies the 14 runtime files listed in `snapshot.py` into a fresh
read-only tree and checks paths, modes and contents before and after use.
There is no Lake, source tree, compiler or operator account in the test tree.
The test uses the current unprivileged UID as a stand-in for the artifact
owner. It rejects tampered code, checker and ELF, writable pin files and
unexpected Python module shadows. These checks detect changes, not provenance
or a signature.

The test verifies both units offline with generators disabled. It runs the
storage preflight and uses `systemd-socket-activate --seqpacket --inetd`
to exec the supervisor on first connection with the listener on stdin.
It substitutes checkout and throwaway storage paths. The runtime PATH contains only `/usr/bin`.
It checks a real guest result, rejection of a replay, then pauses a live
checker guardian and sends TERM only to the supervisor. The lock must stay
held through supervisor exit. After resume the checker and guardian must
exit and the lock must be available. Only test-owned processes are signaled.

This exercises the fd handoff, **not** PID 1, service identities, access
between different UIDs, mount checks, namespace restrictions, unit stop
ordering, cgroup enforcement or the configured backlog. Validate those and
size the limits under load on a separately authorized target.

## Startup integrity boundary

The template assumes a separately reviewed, root-owned verifier at
`/usr/libexec/form-verify-tree.py` (source `verify_tree.py` here), a root-owned
immutable artifact tree and a separate root-owned read-only approval file
`/etc/form-kernel/runtime.sha256`. The verifier uses only the system Python
standard library under `-IB` before running anything from the candidate tree.
Directories and checker must be mode 0555, other files 0444 with no hard
links. The expected fingerprint is the lowercase output of `fingerprint`
over an **independently accepted** reference tree followed by one newline.
Do not derive it from the machine's candidate at activation. A failed
`ExecCondition` prevents entry into the candidate. No pin is provisioned
here. A trusted service manager must independently bind both unit files and
protect all ancestor directories and mount points against replacement for
the full lifetime. This is a template, not a release authorization.

## Operator assumptions

* One socket and one service, not one instance per client. The manager owns
  `/run/form-kernel` (root, 0755) and its root:form-clients 0660 socket.
  Only trusted local clients with stable, distinct, non-recycled UIDs belong
  to that group. Never pass connected sockets between tenants. The static
  non-login `form-kernel` user and private group must be separate from clients.
* Provide an immutable trusted `/opt/form-lang` with prebuilt artifacts,
  including the native checker built by `lake build formcheck`. Keep the wrapper,
  checker and image together. No home cache, toolchain or downloads at runtime. Keep procfs, pidfds, memfd sealing and executable JIT memory
  available for the guardian, checker and QEMU TCG. The sandbox does not
  isolate these trusted components from one another or from the lane stores.
* Pre-provision `/var/lib/form-accounts` and `/srv/form-anchors` as 0700
  service-owned directories with trusted, non-writable ancestors. The latter
  must be a separate durable non-rollback mount outside account backups.
  Use that same absolute `FORM_ANCHOR_ROOT` and service identity for offline
  provisioning of 0600 `<uid>.db` files. Never reset or restore anchors.
  The mount assertion and preflight do not establish storage authenticity,
  durability or rollback resistance. Independently bound disk and I/O.
* On cgroup v2 with controllers enabled, the entire pool including descendants
  shares two CPUs worth of quota, 128 tasks, 1536 MiB memory pressure threshold,
  2 GiB hard memory limit and no swap. Two workers accept from a listener with
  requested backlog 16 (kernel queue semantics apply). No fairness guarantee
  or aggregate bound across other services.
* Quiesce admission by stopping the socket and service together. TERM goes
  only to the supervisor, which kills ingress workers. Guardians independently
  drain adopted children before releasing lane locks. Track the cgroup to
  empty with no forced kill or stop timeout. A stuck drain can block shutdown
  indefinitely. Investigate offline rather than signaling the group. OOM,
  host failure or external kills can still defeat guardian protection.
  One start per loaded unit limits socket-triggered retries after failure.
  Review failures and confirm an empty cgroup before resetting the start
  limit. Manager garbage collection or reboot can clear that limit too.

## Offline review artifact

Build and validate first with `scripts/check-serverless.sh`. From the same
trusted checkout, `python3 -B scripts/formservice/review.py /path/to/new-review.tar`
requires a new filename in an existing private directory. It runs the paired
checks from a fresh 14-file snapshot, then emits a deterministic tar with
fixed ownership, timestamps and modes. It never installs, signs, uploads,
replaces an existing output or generates an approval file. The operator pin
and external verifier are deliberately excluded, as are account state, keys,
anchors and host provisioning. The hash output identifies what was exercised,
not what is safe to approve. The tar is reproducible for identical input files;
that does not establish a reproducible compiler build.

`python3 -B scripts/formservice/test_review.py` checks every entry and mode,
rebuilds the archive independently, and rejects overwrite and failed boot.
The review directory must be trusted and cannot reside inside the staged tree.
