# M1: one host artifact

The development command now uses `bootstrap/files.form` directly. See
[Form host](FORM-HOST.md) for its bounds and Linux assumptions. This page
records the independent QEMU adapter and the modeled publication contract.

**Contract.** On a normal return from `scripts/native_artifact.py`'s `publish_bytes`,
the chosen directory entry names a regular file containing exactly the source
bytes. On a synchronous publication failure the entry is unchanged, including
absence. The commit point is one successful same-directory rename. Existing
open handles and hard links to an old file still refer to its original inode.
This is a byte contract, not preservation of permissions or other metadata.

**Proved in Lean:** `FormLang.Stage2.Artifact.preserve` and `.publication`
characterize failure and success of [`Artifact.publish`](../FormLang/Stage2/Artifact.lean).
[`NativePublication.finish_exact`](../FormLang/Stage2/NativePublication.lean)
adds both cursor checks and lossless narrowing for ELF.
`NativeFileProtocol.run_refines` proves that the modeled byte extraction,
descriptor checks and rename decision implement that contract. `machine_file`
connects this to a stopped physical snapshot corresponding to the modeled
compiler state. `machine_extract` recovers the exact candidate from any such
snapshot. For the bootstrap's pinned ELF builds, `NativeFileProtocol.checked_exact`
proves rejection preserves the destination even for arbitrary candidate bytes.
`NativeBootstrap.checked_reboot` proves that a successful checked publication
against the modeled seed supplies a bootable next generation without requiring
a faithful dump. This is an integrity guarantee, not proof that a matching
candidate was computed by the guest. **Reviewed and tested,
not mechanized:** the correspondence below from Python and OS operations to
those arguments. This does not verify the interpreter, kernel, guest monitor
or transfer from guest RAM.

## Correspondence

Before starting the compiler, the adapter reads back the entire framed input
from physical address `0x82400000`, including padding and the terminator.
`NativePhysical.input_entry` proves that exact readback of an admitted frame
and zero-filled mapped data RAM outside it establish the initial target memory
relation. The adapter checks the frame, not the rest of RAM. QMP read fidelity,
initial clearing and preservation until payload entry remain assumptions.

`scripts/rv64_guest.py` waits for QMP shutdown with the CPU stopped and checks
the final UART report including a complete unsigned 64-bit decimal counter.
It does not force a stop on a partial report. `scripts/native-build.py` passes
the immutable packed bytes directly to the publisher. There is no intermediate
packed file or child publisher. `scripts/bootstrap.sh` requires byte equality
against the pinned ELF before opening the destination directory for either
self-build and for the pipeline ELF. The later `cmp` checks remain independent.
The reference must be trustworthy and stable. Ordinary builds without a
reference still rely on faithful extraction. The standalone `native-artifact.py`
CLI retains the file reader below, defaulting to the observed input length.

| Host step (POSIX operation, not a particular kernel ABI) | Abstract observation |
| --- | --- |
| Standalone only: binary open, read up to `expected + 1` bytes, close. Reject negative counts and wrong lengths before opening the parent. | `source = some data` on exact input. Rejection or read error gives `source = none`. Zero bytes are valid for count zero. |
| Open the parent once with `O_DIRECTORY`. Inspect the basename via `os.stat(dir_fd=..., follow_symlinks=False)` (`fstatat` without following the last symlink). | `prior` denotes absence or the bytes of the original regular file, not its inode number. Nonregular targets are rejected without mutation, outside the byte model. |
| Create a distinct sibling via `openat` with `O_CREAT`, `O_EXCL`, `O_RDWR` and mode `0600`. Check `fstat`, full `write`, `fsync`, exact size and `pread` at offset zero on that same descriptor. Require successful `close` and recheck both entry identities without following links. | Parent, setup, I/O or identity failure gives `stage = none`. A mismatching readback fails the equality guard. An accepted `stage = some data` means every byte matched, including an empty file. |
| `os.replace` with the same parent fd for source and destination (`renameat`). | `renameOK` is the result of this call. Before it, `renameOK` is immaterial on any rejecting branch. |

Until rename, writes affect only the newly created inode. Even for an absent
target the stage name differs in its first character. A failed exclusive create
never authorizes cleanup. Cleanup after other failures only attempts `unlinkat`
on the stage and may leave a sibling if cleanup itself fails. Thus a rejection
or failed rename yields `(false, prior)`. With accepted bytes and a successful
rename, the new entry refers to the verified inode, yielding `(true, some data)`.
Releasing the parent fd is not another commit check: a close error there does
not turn success into failure.

## Assumptions and limits

* Use a trusted parent path at open, a stable private source and no concurrent
  changes to either entry or its contents. The target is relative to the opened
  directory, even if an ancestor is renamed. To interpret it by the original
  path, keep that path stable. Device/inode checks catch some substitutions,
  not inode reuse, in-place edits or a race between the last check and rename.
* Require local regular-file semantics, coherent reads and atomic rename with
  unambiguous failure leaving the target unchanged. Exclude ambiguous I/O
  outcomes, including remote retries and a rename that takes effect but reports
  failure. `fsync` on the stage is not a directory sync or a crash guarantee.
* No claim about process death, asynchronous exceptions, later errors in the
  caller (including logging or temporary directory cleanup), multiple outputs,
  or a result inferred solely from a parent process exit code.

## Controls

```sh
python3 scripts/native-artifact.py --test
python3 scripts/test-native-io.py -v
python3 scripts/test-compile-image.py
```

The first checks binary and empty replacement, hard links and input errors.
The second injects synchronous faults and namespace changes into the production
publisher, including a renamed parent, collisions, changed entries, a trailing
suffix, and failures closing the stage versus the directory. The third runs
the adapter against a simulated guest. For a real guest, build
`bootstrap/native.form` with `scripts/native-build.py` to a fresh scratch path
and compare it byte-for-byte with `bootstrap/native.elf`.
