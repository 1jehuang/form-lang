# Native Form development packages

Use a stable, trusted Linux x86-64 checkout and **new** output paths. No
Git, shell subprocess, language runtime, external archiver or external
proof checker runs inside either command. The first command is a snapshot
of local files, **including local changes**. Inspect the names and digests
before using it as the required input to the second command.

```sh
PATH='' ./form --snapshot kit.sha256
PATH='' ./form --package kit.sha256 form-linux-x86_64.tar.gz
```

For the exact current Git commit, not local changes, the compatibility
adapter `scripts/package-form.sh NEW_ARCHIVE.tar.gz` selects the commit once,
stages its blobs in a temporary directory and invokes that commit's Form
commands with an empty `PATH`. The adapter requires a shell, Git and ordinary
file tools. Both paths use one encoder and one validation path.

## Files and identity

* `bootstrap/package.form` combines the audit's sorted top-level Form proof
  inventory, all installed host module paths, and the closed list in
  `bootstrap/host.txt` starting at row 680. Required roots start at 200.
  A new top-level proof is included even without an import. Files elsewhere
  are not included by recursive discovery. No Lean sources, Python scripts,
  Git metadata, compiled proof cache or external RV64 executable is shipped.
* `docs/FORM-KIT.md` becomes the archive's `README.md`. When the former is
  absent, a standalone kit uses its own README. The pin for each of the
  eight toy-proof sources, the comparator and the reviewed policy registry
  must match the running executable. Changing the manifest cannot reseal
  any of them. The packaged `form` must match `/proc/self/exe` in full.
* Each nonempty regular input is read as a snapshot. The manifest is a
  sequence of lowercase SHA-256, two spaces, relative ASCII path and LF,
  sorted by those paths. It is **compared**, never interpreted as a list
  of files to open. The generated `KIT.sha256` contains those exact bytes.
  `REVISION` contains the lowercase SHA-256 of that file followed by LF.
  These two synthesized entries are not in the manifest. This names the
  distributed contents, not an entire Git repository, author or signature.
* The archive uses one stored-DEFLATE gzip stream, USTAR regular files under
  `form-linux-x86_64/`, UID/GID and times zero, mode 0755 for `form` and
  0644 otherwise. The limits are 4096 total entries, 99-byte full names,
  6,400,000 bytes per hashed file and 8 MiB for the entire encoded archive.
  The checkout, file types, path lengths and scratch memory must also meet
  the [host constraints](FORM-HOST.md). A manifest alone does not guarantee
  the inputs fit, compile or pass proof checking.

## Validation before publication

1. `tar.form` checks sorted safe names, uniqueness, directory conflicts,
   modes, byte bounds and framing while encoding. `untar.form` independently
   reads the stream, checks lengths, CRC, headers, padding and every
   extracted byte against the original descriptors. It is **not** a
   general-purpose reader for untrusted archives.
2. In a fresh private directory under the output parent, `kitrun.form`
   materializes the **decoded** snapshot. It executes `./form --bootstrap out`,
   `./out/form3 --audit` and `./out/form3 --check examples/mixed.form` with
   no environment. Exact child completion, expected modes, and removal
   of the scratch files and directories are required. Procfs, fork/exec,
   open standard descriptors, `/dev/null`, a working system RNG and permission
   to run new files on this filesystem are required.
3. Only then does the parent stage the in-memory archive, check a complete
   readback and create the output with `renameat2(RENAME_NOREPLACE)`. There
   is no fallback to replacement. Snapshot and bare-input exports also use
   this exclusive commit. Assume stable private sources, a trusted output
   parent and unambiguous local filesystem semantics. This is not a
   filesystem transaction, hostile-process isolation or power-loss recovery.

`python3 scripts/test-native-kit.py` independently constructs the bytes
from Git, checks the extracted inventory and modes, repeats the operation
with only the distributed files, and exercises refusal and cleanup. The
Python test and [bare transport observer](FORM-BARE.md) are external
oracles, not kit dependencies. These are reproducibility checks for a
**development** distribution, not proof of the archiver or release approval.
