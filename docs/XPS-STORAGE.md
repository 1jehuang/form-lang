# A persistent Form Btrfs project on the XPS

Run as your ordinary Arch user, from the repository root. Pick a **new**
directory on the Linux Btrfs filesystem backed by your NVMe drive. The
launcher takes a directory, not an image, device or mount. It does not
select, probe or take control of the physical controller. On another host
it uses the filesystem you chose, without asserting that it is NVMe.

```sh
python3 -B scripts/xps/btrfs_session.py --new "$HOME/form-notes"
```

Each interactive launch runs the normal checked Form build and EFI link.
Allow time for the build (potentially tens of minutes). Use the
[XPS Arch prerequisites](XPS-LINUX.md#linux-readable-btrfs-volume), including
user namespaces for initial `mkfs.btrfs`, QEMU, OVMF, mtools, the pinned
systemd-boot, Bash and coreutils. At `form>` try these lines:

```text
mkdir docs
write docs/note.txt First draft
append docs/note.txt From the Form guest
ls docs
cat docs/note.txt
write unit.form registers x result
append unit.form result = x + x
append unit.form theorem doubled : out1 = in0 + in0 by affine
check-rows unit.form
sync
exit
```

**Only `exit` saves.** Wait for `Saved Btrfs generation N`. `sync` flushes
the guest's working copy, not the published project. Ctrl-C or EOF at the
prompt discards the session, even after `sync`. To check the saved image
without a boot, then resume it in a new Form VM:

```sh
python3 -B scripts/xps/btrfs_session.py --check "$HOME/form-notes"
python3 -B scripts/xps/btrfs_session.py "$HOME/form-notes"
```

Try `cat docs/note.txt` and `check-rows unit.form`. The guest runs the same Form
compiler as the checked build. Expect `checked doubled by affine`, then
type `exit`. A session with no edits reports
`Unchanged` and leaves the saved file byte-identical. `help` lists the other
commands, including `rm` and `rmdir`. `write` replaces a file and `append`
adds a line. Both take literal text and add a newline. Use 1 to 255 printable
ASCII characters per command. Separate arguments with one space. Each path
component starts with a letter or digit and can also contain `.`, `_` and
`-`. Paths are relative to `/persist/project` in the guest, never the host.

## What runs and what survives

* The [launcher](../scripts/xps/btrfs_session.py) uses the existing designated
  [TCG NVMe configuration](../scripts/xps/test_persist_media.py). Namespace 1
  is a disposable EFI boot disk. Namespace 2 is a fresh, private regular file
  containing a copy of the project. Form drives the emulated NVMe device and
  [publishes Btrfs metadata](../scripts/kernel/CowCommit.form). There is no
  KVM, network, host share, raw disk access, host mount or firmware change.
* A fixed Arch Bash command loop in the guest reads `/dev/tty1` via virtual
  PS/2 keyboard events over private QMP pipes. It does not evaluate shell
  source. Replies come from Form's framed output. The launcher checks each
  command echo and the final sync, close message, kernel exit and matching
  QEMU status. A failed boot or save, malformed reply, command mismatch or
  excessive output (4 MiB framed per session) stops publication.
* Keep the directory private (0700), exclusively yours and stable. `--new`
  requires an absent or empty directory. Reopening requires its single-link
  `project.btrfs` (0600), the designated anchor and consistent Btrfs graph.
  Do not import other images, edit the directory concurrently or store
  sensitive data here. The launcher locks the directory. After a checked
  close it validates the filesystem ID and new generation, fsyncs the file,
  replaces the saved image atomically and fsyncs the directory. An abrupt
  host interruption may leave private `.session-*` scratch files, which are
  not used for recovery. If interrupted during replacement, check and reopen
  before retrying. This is not a physical power-loss guarantee.
* The 128 MiB image is **not** 128 MiB of project space. The
  [workspace bounds](DESKTOP-STORAGE.md) include 32 entries total (the
  marker and project directory consume two), one 16 KiB metadata leaf and
  960 four-KiB sectors for non-inline data. Keep projects small. A write can
  succeed in RAM and fail at sync. This is not general writable Linux Btrfs.

`--check` runs [btrfs check](https://btrfs.readthedocs.io/en/latest/btrfs-check.html)
`--readonly --check-data-csum` on a pinned, read-only descriptor for a fresh
copy and verifies that its bytes did not change. For the disposable end-to-end
test, run `python3 -B scripts/xps/test_btrfs_session.py`. It edits a new project,
kills its private VM after sync, reopens the last saved text in Form and
checks its hash with an independent Linux guest mounting only a read-only
snapshot inside QEMU. Fast negative controls: `python3 -B -m unittest scripts.xps.test_btrfs_session`.
