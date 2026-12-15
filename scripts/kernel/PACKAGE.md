# Offline resident runtime

This is a development copy of the **existing guarded `serve.py` service** for
a trusted x86-64 Linux host. It does not install, provision, sign, approve or
start a service. Neither the export nor the verifier executes candidate code.

## Rehearse locally

From a trusted checkout as an unprivileged user, after the normal
`scripts/kernel/build.sh` build has produced both artifacts:

```sh
/usr/bin/python3 -IBS scripts/kernel/test_package.py
```

The test does not build. It uses a private temporary directory outside the
checkout (a short path on an executable filesystem), two independent exports
of the same inputs, and a detached verifier. It rejects altered bytes, modes,
links, extra or missing entries, changed versions and unsafe references. Only
after verification does it use the packaged `ingress.py --init-fuel` on a
throwaway account and a separate private anchor directory. A private
`AF_UNIX/SOCK_SEQPACKET` listener goes to `serve.py` on fd 0. The test checks
42 twice at successive epochs, replay refusal, then bit count 3 with the same
guardian and the exported `residentCheck`. It sends SIGTERM only to the
service, checks a clean drain, unlocked lane and final epoch/fuel (3/8),
then verifies the tree again. It does not contact a service manager or use
existing accounts. The two exports test consistency, **not** independent trust.

## Export and compare

For a local copy, use a new name under an existing, trusted, private 0700
directory outside the checkout. Use canonical absolute paths without links.
The exporter refuses to merge with or replace an existing destination.

```sh
stage=$(mktemp -d)
env -i PATH=/usr/bin /usr/bin/python3 -IBS scripts/kernel/package.py \
  export "$stage/runtime" > "$stage/observed.json"
```

Keep `package.py` and the trusted reference **outside** the runtime. For the
reference, retain the exact JSON stdout of a separate export of independently
accepted inputs on the expected host profile. Protect it as a single-link
regular file, mode 0400 or 0444. The verifier expects the invoking effective
UID to own the tree and reference. Never use the candidate's `observed.json`
as its own reference. No reference is distributed here.

Before any entry, including imports, use a separate trusted copy of
`package.py` and the independent reference. No checkout is needed for this
step. With `trusted` and `runtime` naming those absolute directories:

```sh
env -i PATH=/usr/bin /usr/bin/python3 -IBS "$trusted/package.py" \
  verify "$runtime" "$trusted/reference.json"
```

Require exit 0 before proceeding. Success prints the matching report. The
verifier checks directory ownership and modes before descent, exact inventory,
regular files with no hard links, modes and contents. Like
[`verify_tree.py`](../formservice/verify_tree.py), it hashes a domain prefix
(`form-resident-runtime-v1` then NUL) followed by each sorted ASCII relative
filename, NUL and raw SHA-256 of that file. `content_sha256` is independent of
location and host. The **whole** report must match byte for byte, including
format, per-file hashes and host versions. A kernel or tool version change
requires a fresh independent comparison. The verifier also enforces the
105928-byte resident witness SHA-256
`17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657`
without consulting the candidate's `machine.py` or trusting a report for it.

## Contents and host contract

All directories including the root are 0555. The only 0555 file is the
native `.lake/build/bin/residentCheck`. The other twelve are 0444:

* `.lake/serverless/resident.elf`
* `scripts/kernel/{serve,service,machine}.py`
* `scripts/serverless/{anchor,endpoint,guard,ingress,inventory,isolation,paired,supervisor}.py`

`paired.py` is a transitive import, not a second VM path. There is no paired
image, source checkout, compiler, Lake, Lean installation, cache or account
state in the export. The checker needs the system ELF loader and glibc
libraries. The host supplies `/usr/bin/python3` with SQLite and ctypes,
`/usr/bin/prlimit` and `/usr/bin/qemu-system-x86_64` with microvm, firmware
and TCG. Version fields record the Linux kernel, libc, Python, SQLite and the
first `--version` lines of the two trusted system tools. These are not hashes
of host software. Linux must allow procfs child enumeration, pidfds, subreaping,
sealed memfds, executable TCG memory, local file locking and durable SQLite,
rename and fsync operations.

The supervisor still supplies the exclusive listener, finite backlog, limits,
stable non-recycled UIDs and private stores required by
[`serve.py`](serve.py) and [`anchor.py`](../serverless/anchor.py). Only after
preflight, the existing entry is `/usr/bin/python3 -BES
RUNTIME/scripts/kernel/serve.py PRIVATE_ACCOUNTS UID [UID ...]` with a trusted
empty working directory and only `PATH=/usr/bin` and an absolute
`FORM_ANCHOR_ROOT` in the environment. `-BES` keeps the verified script imports
while disabling bytecode writes, Python environment settings and site startup.
Never delegate connected sockets. Keep durable, non-rollback anchors outside
account restores. The test's disposable directories do not provide that property.

Matching bytes and versions establish **integrity relative to the reference**,
not build provenance, host authenticity, isolation or release approval. Assume
a trusted owner, supervisor, tools and stable protected paths, ancestors and
mounts from verification through shutdown. Read-only modes do not prevent an
owner changing files or a concurrent path replacement. This is a local
single-UID rehearsal, not a multi-user deployment test.
