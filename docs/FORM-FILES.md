# Checked file service: proof boundary

`FormLang/File*.form` models the ordered decisions in `bootstrap/files.form`.
The result is a **conditional Form proof about the file protocol**, not a
proof that the register program, host, filesystem or checker implements it.
No axiom, production import, seed or admission rule is added here.

## Which result to use

* `FileRead.fileReadResult` (the declaration is `fileReadResult`) separates
  a full snapshot, matching descriptor and successful close from an exact
  first failure with the old caller bytes. The byte stream denotes the
  contents of the requested span, not the entire caller address space.
* `fileHandoff` in `FileHandoff.form` derives `Handoff (FAll p) data Next
  prior ok out` for the actual `fileStage` guard sequence `p`. The inputs
  are an ordered `fileExec` trace, per-call and representation contracts,
  distinct sibling construction, and `fits -> Next data`. Neither `HEffect`,
  an `HChecks` certificate, nor successful publication is a premise.
  `handoff_effect`, `handoff_success` and `handoff_failure` in `Handoff.form`
  apply directly. A successful output contains the checked bytes and supports
  `Next` on those bytes. Failure keeps `prior` and refutes the full guard.
* `fileImageHandoff` in `FileImage.form` instantiates the width-four guard
  and obtains `HImage` on the published file. Its prerequisites include
  `HFormCheck`, `HElfOK`, `HChunks`, and natural counts. Use radix `h256`
  for the host. `fileImage` applies `hExtractExact` from `NativePublication`.
  The image is not supplied as a premise. This does not prove the cursor
  checks or derive chunk decomposition from machine memory.

`FileFlow.form` represents each test by its proposition, current diagnostic
and failure action. `FRun` either witnesses that test and continues or
refutes it and exits there. Later observations need no witnesses on failure.
`fNext` proves the first-fault rule by induction. `FFirst` runs the same
sequence with normal completion impossible. `fileStageBuilt` specializes
this induction to the 27 publication tests. This is partial correctness
of finite observed runs, not termination or decidability of arbitrary
propositions. Independent observations for unreached calls can be filled
with defaults satisfying the conditional contracts. A zero return from a
failed syscall must never be fabricated to represent missing evidence.

## Interface to the register program

Interpret the following as **preconditions** when applying the theorems to
Linux. Guard names denote individual test results, not approval of an
artifact or a summary of a whole transaction.

| Diagnostic | Labels and observations |
| --- | --- |
| 1, 2 | Request mode, size at most 8388608, width 1/4/8. `pathname` through `pack_path`: in-range byte path, NUL before 4096, basename 1..255, no publication to `.` or `..`. |
| 4, 5, 3 | `entry_stat` state 1: regular input and size within limit. `measure`: valid span, exact division, no wrap. `open_read`, state 2: valid descriptor, regular file, matching device/inode, matching size. Successful read of exactly that size, successful close. |
| 3 | On publication `measure` and `narrow` precede opening the parent. Supply the exact input byte length `hLen data`. `FFit h256` for bytes, `FFit (hW32 h256)` for quads, no additional check on unsigned host words for width eight. |
| 6, 7 | `directory`: valid pinned parent. State 3 admits a regular target or ENOENT only. Fresh mode additionally requires absence. `stage_name`: exactly 16 random bytes, exclusive creation, state 4 regular descriptor. |
| 8 | `stage_fd`: successful write with exact return count, zero chmod and fsync returns. |
| 9 | State 5: regular descriptor, same device/inode, exact size and mode. Successful pread at offset zero, full count, `compare` inclusive of `last`, successful close. |
| 10 | State 6 regular sibling and identity, state 7 target regular or ENOENT and unchanged slot. State-6 stat failure enters cleanup. A regular but different sibling goes straight to `close_parent`. |
| 11 | One same-directory rename. Only a zero return commits. Parent close cannot reverse it. |

Modes 1 and 2 respectively follow or do not follow the final input symlink.
Publication uses no-follow entry checks. Descriptor success means a returned
fd in `[0,2147483647]`. A regular stat requires a successful call and mode
in `[32768,36864)`. `hMissing` is reserved for ENOENT, never an arbitrary
stat failure. `HInspected` supplies well-formed slots, not their equality.
`[50008]` in the service starts at zero and is set only for ENOENT on the
first input lookup (state 1), for optional fixture detection. That is still
failure 4. A later disappearance, read error or failed close is not that
signal. The additional flag is not part of `FReadPost` or proved here.

| Mode | `fresh` | chmod | `want` including regular-file bit | `rename` observation |
| --- | --- | --- | --- | --- |
| 3 | `VoidP` | 0600 | 33152 | `renameat` |
| 4 | `VoidP` | 0700 | 33216 | `renameat` |
| 5 | `HTrue` | 0644 | 33188 | `renameat2(RENAME_NOREPLACE)` only |

`fileFresh` proves that both target slots are absent when the fresh guard
passes. The syscall selection, its no-replace semantics (including refusal
on a collision), and no fallback are part of the interface. No second
rename is represented. The proof does not infer a stable destination from
two equal stat samples.

## Data and syscall contracts

1. **Read.** Open at offset zero. A successful descriptor stat reports the
   length of the same stable source snapshot used by the read. A successful
   read transfers `HTake src cap buf` for some effective cap at most `n+1`.
   The returned count is `hLen buf`. This permits a short transfer, including
   zero, not a fictitious full read. `fileFull` eliminates the strict-prefix
   case using the two size tests. `fileSnapshot` constructs `HProbe`; it
   does not assume a full-cap read. Only the post-close branch delivers
   scratch bytes. Unpack into caller words remains a representation contract.
2. **Pack.** Use finite unsigned source words, exact byte lengths and private,
   nonaliasing scratch. `fileOctets` proves width-one bounds, `fileNarrow`
   uses `hNarrowExact` for lossless width four from full chunks. Native
   packing of width eight is not verified here. The guards operate on the
   selected complete span. Empty spans execute no source-word check.
3. **Write and readback.** The write result distinguishes errors from an
   actual count `w`. No equality of the resulting stage `tmp` with the
   requested data is assumed. State 5 reports `hLen tmp` on successful stat.
   Successful pread at zero returns `HTake tmp cap buf` with count `hLen buf`.
   Use an effective cap bounded by the request; soundness does not need that
   upper bound. `fileShortWrite` and `fileShortPread` refute the full guard
   for short counts. Treat syscall errors as failed guards, not short
   successful transfers. The stage remains stable through rename.
4. **Comparison.** `last = floor(size/8)`. The two packed windows each have
   `last+1` words and decode independently to their own byte streams at the
   corresponding lengths (`FWindow`). The same deterministic decoder serves
   both. `HScan` is on those **words**, including the final partial or extra
   zeroed word. `fileCompare` and `filePread` derive byte equality and
   `HPread`. Incorrect padding can reject but cannot excuse a mismatch.
   `fileStageChecks` builds `HChecks` and `fileRecorded` builds `HRecorded`
   for the concrete `hLog`. `hChecksSound` then gives `HStage` and equality
   with `tmp`. The proof does not assume equality from a write return.
5. **Stable paths and effects.** Use a trusted pinned directory, stable
   resolutions and metadata, no unmodelled writer, no pathname aliases,
   unambiguous local rename and no change to the destination from noncommit
   operations except a possible unlink of that very name. `HSibling` uses
   the first-character rule from `NativeFileProtocol`; it does not certify
   the random suffix. `FMove` projects successful rename to the stage bytes
   and failed rename to no mutation. All early failures, including a failed
   rename, enter the no-commit projection `FRemove`: only a sent, successful
   unlink of the destination name could remove it. `fileRetain` rules this
   out using `hSiblingNe`. These are single-slot syscall semantics, not a
   durability, directory-wide isolation or crash-consistency theorem.

Failure actions are 0 halt, 1 close input, 2 release parent only, 3 abort
before recording identity, 4 close stage then inspect, 5 inspect without
another close. For cleanup instantiate `send a` with `FSend a inspect
(hFound d i) seen`, using **state 8's own** successful regular stat and
slot. `fileNoCreator` forbids unlink after failed creation. Action 3 follows
exclusive creation but failed initial fstat, so it unlinks without an identity
check and depends on stable paths. For other actions `fileCleanupIdentity`
requires a successful check and equal slot before any unlink. Unlink or
close may fail. `FReply` records status, count, diagnostic and action, not
resource reclamation. The destination theorem even allows arbitrary `send`
because the sibling is distinct. It does not promise no leftover stage.

The proofs do not connect instruction execution, register state, host
syscall dispatch, ABI layout, unsigned error decoding, path scanning,
address arithmetic, the divide loop, loop termination, actual zeroing,
random generation, mode selection, or host pack/unpack to these observations.
They do not prove the running checker, bootstrap provenance or Linux correct.

## Checks and controls

Run each endpoint with the sibling imports in place:

```sh
for f in FormLang/File{Flow,Read,Compare,Stage,Commit,Handoff,Image,Clients,Reject}.form; do
  ./form --check "$f" || exit 1
done
```

`fileEmptyClient` constructs a fresh empty-file run, including the extra
comparison word and a present empty output (not absence). `fileCollisionClient`
constructs a failed exclusive open, code 7 and parent-only exit despite a
later write fault. `fileBadClose` witnesses a full one-byte input followed
by close failure, no delivery and code 5. `fileRejectTruncation` refutes
accepting 256 as a byte. `fileRejectForeign` refutes cleanup of a changed
device with the same inode. These are proofs in the model, not syscall tests.

Observed negative checks on private copies: replacing `fileEmptyClient`'s
output with `hAbsent`, changing `fileCollisionExit` from `fileMiss f7 h2` to
`fileMiss h8 h2`, and replacing both occurrences of `FFit h256 (hCons h256
hNil)` by `FFit h256 (hCons h1 hNil)` each returned 1 with the corresponding
declaration failing type checking. No invalid declarations are shipped.
