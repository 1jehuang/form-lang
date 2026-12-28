# Durable Form workspace

The writable Btrfs path can save a **3,932,160-byte regular file** or a
project whose non-inline files use **960 four-KiB sectors** in total. That
is 3.75 MiB, up from 2 MiB. This is a snapshot limit, not the raw size of
the test disk. It applies to the designated second namespace, including
its `/persist` view and the selected writable root. It does not enlarge
the monitor's volume, the older two-bank format or the read-only EFI root.

## What fits

* Charge a regular file of 0 through 2,048 bytes to the metadata leaf.
  For a larger file charge `ceil(bytes / 4096)` sectors. Sum **after**
  rounding each file. A 1 MiB document plus a 2,880,512-byte preview
  costs 256 + 704 sectors. Another 2,049-byte file costs one more sector
  and cannot be saved, even though the three byte lengths sum to less
  than 3.75 MiB.
* `statfs` and `fstatfs` report 960 blocks of 4,096 bytes and 32 entries.
  Free blocks reflect the staged tree. This is not a guarantee that a
  save will fit. Directories, symlinks and files together consume the 32
  entries. The single 16 KiB filesystem leaf must fit all keys, names,
  backreferences, inodes, inline contents and attributes. There are eight
  `user.*` slots in total, not eight per file. Relative paths still have
  a 2,047-byte limit and components a 255-byte limit.
* A write to a RAM-backed descriptor is not itself a durable save. Check
  the result of syncing. A full-size unnamed file can be published with
  `linkat(AT_EMPTY_PATH)`. One extra byte is `EFBIG` at that gate and
  leaves the inode detached. A multi-file staged tree can also exceed
  the rounded budget at commit time.

## Placement and publication

The fixed 128 MiB test filesystem has a SINGLE data group covering
`[0xd00000, 0x1500000)`. Each large file has one whole, uncompressed extent.
Extents follow inode order without gaps and form one run. The last sector
of each file has zero padding covered by its CRC32C. The two normal write
windows are `[0xd00000, 0x10c0000)` and `[0x1140000, 0x1500000)`. Each
holds a full generation. They leave a 512 KiB gap.

[The allocator](../scripts/kernel/CowGraph.form) does not assume an
imported run starts in a normal window. With no live run, or a live run
starting at or beyond the low window's end, it chooses the low window.
Otherwise it starts at `max(0x1140000, old_start + old_length)`. A displaced
run can leave less than 3.75 MiB at the right. `cqRun` must accept the
entire new span before any write. It does not split the run or overwrite
old data to make it fit. [The page gate](../scripts/kernel/CowPort.form)
checks the planned and live ranges again for each data write.

[Publication](../scripts/kernel/CowCommit.form) stages a separate graph,
rechecks accounting and checksums, writes the data and fresh DUP metadata,
then flushes, writes the secondary superblock, flushes, writes the primary
and flushes again before success. An ambiguous I/O completion poisons
further commits in that boot. A failed secondary write can leave new data
and metadata in free space while the two old roots still agree. A cold boot
can recover those old roots. If the superblocks disagree, Form refuses the
volume rather than guessing the acknowledged generation.

## What Form checks

The normal [architecture](../scripts/kernel/Architecture.form) requires
`cawCapacityChecked` and `ccFreshChecked` in addition to the existing
flow and publication obligations. These are not approvals of test output.

* [CowArenaBounds](../scripts/kernel/CowArenaBounds.form) checks fixed
  word additions with carry and no top-bit overflow. The same constants
  used by the plans relate 960 sectors to the 3,840 checksum bytes, the
  3.75 MiB cache, each `0x440000`-byte working half and their `0x880000`
  allocation. They also cover both disk windows, the superblock usage
  envelope, the per-record span and relay headroom. The 4 MiB relay is
  unchanged.
* [CowGraphPlan](../scripts/kernel/CowGraphPlan.form) uses `CcFresh` in the
  flow of the actual `ccAddress` procedure. Given the ordered comparison
  and stable old-length read premises, the proof covers the empty case,
  the low window ending no later than the old start, and the right side
  starting at or beyond both the high-window base and the old end. The
  independent size, adjacency, remaining-room and non-overlap gates still
  apply. This is a conditional branch law, not a model of flash hardware.
* The [drift controls](../scripts/kernel/test_cow_layout.py) change arena
  sizes, window boundaries, loads, data limits and placement. They also
  replan selected defects in a private source copy. Refreshing a source
  digest must not make the wrong branch or bound pass its named proof.
  The stock publisher checks the reviewed guest, host and linked image
  before the EFI harness loads the supervisor. The revised program has
  121,799 physical instruction sites (477 port sites and 121,322 ordinary
  sites). [The physical decoder](../scripts/kernel/access/PureExtent.form)
  requires this exact count. Keeping the previous byte length did not
  preserve the instruction count.

## Disposable checks

Run as an ordinary user with the [XPS test prerequisites](XPS-LINUX.md#linux-readable-btrfs-volume).
These commands do not accept disk paths. The only writable target is a
fresh private file. No host mount, physical disk or firmware change is
part of the test.

```sh
python3 -B scripts/xps/cow_workspace.py
python3 -B scripts/xps/test_cow_media.py
python3 -B scripts/xps/test_volume_root.py
```

The first command isolates the large workspace scenario. The second
includes it plus the mounted quota client, Git, legacy 2 MiB exchange,
metadata and failure tests. The third exercises the writable-root selector.
Each command builds a checked guest. Use the suite rather than running
both of the first two commands when a separate repro is not needed.

[The workspace test](../scripts/xps/cow_workspace.py) uses fresh random
bytes, an explicit file sync and a nonzero process exit. It checks the
extent bytes, CRC coverage, free space, references and generation change.
A separate Linux guest runs `btrfs check --readonly`, mounts a read-only
snapshot and checks the complete inventory and hashes. Cold Form readers
receive neither the payloads nor the expected digests in their boot archive
and must leave every disk byte unchanged. The test injects a secondary
superblock write error, checks the actual staged sectors and metadata,
reopens the old file and retries from a new boot. Normal replacements go
low to high and back to low, each using all 960 sectors. The test challenges
a named file one byte over the limit, the rounded aggregate budget, a
last-sector data byte, nonzero EOF padding with repaired checksums and a
displaced live run with an exact-fit suffix.

[The Git workload](../scripts/xps/cow_project.py) runs offline inside a
systemd guest with `/home/guest` pointing to `/persist/project`. Its 3 MiB
tracked dataset has a compressible prefix and a fresh note at the end.
The worktree extent is not compressed or sparse. This keeps the separate
Git object small enough to fit the same budget. A new Form boot checks
both the working file and the committed blob. [Linux](../scripts/xps/cow_project_linux.py)
independently checks the filesystem, Git object graph, branch, index,
tree entries, clean status and file digests.

These guest observations do not prove power-loss behavior, arbitrary Linux
Btrfs compatibility, permission enforcement, support for general home
directories or physical-device safety.
