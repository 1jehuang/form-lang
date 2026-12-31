# Read-only SoundWire identification on the XPS

[SdwId](SdwId.form) turns three Cadence PING snapshots into five ordered
bursts of six SCP device-ID reads. On success it returns a **binding** from
physical link and endpoint identity to the current device number, not an
HDA codec address. It only reads and writes private RAM. It does not map a
controller, operate a FIFO, change any device or start audio.

## Which endpoints?

The following nonidentifying Linux `soundwire_intel` bus metadata supplies
the first [guest fixture](SdwId.inc), not hardware inputs to the library.
Names under `/sys/bus/soundwire/devices/sdw:0:*`, `modalias`, `driver`,
`status` and `device_number` showed five attached devices. The Linux
numbers are examples only. Each new probe discovers them from PING.

| Link | `modalias` | UID nibble | Example device | Driver | Map bits |
| --- | --- | --- | --- | --- | --- |
| 0 | `sdw:m01FAp4245v03c01` | not in name | 6 | `sdca_class` | 3:0 |
| 2 | `sdw:m01FAp3557v03c01` | 2 | 2 | `cs35l56` | 7:4 |
| 2 | `sdw:m01FAp3557v03c01` | 3 | 1 | `cs35l56` | 11:8 |
| 3 | `sdw:m01FAp3557v03c01` | 0 | 2 | `cs35l56` | 15:12 |
| 3 | `sdw:m01FAp3557v03c01` | 1 | 1 | `cs35l56` | 19:16 |

The `v03` and `c01` fields must match the version nibble and class byte.
The singleton may have any UID. The four amps require the exact link/UID
pairs above. The `cs35l56` **driver name** is not the part ID: do not
substitute `3556` for `3557`. This binding makes no chip revision, speaker
position, firmware, stream format or analog routing claim.

## Calling contract

Use only `sdwStart` and `sdwTake`. Give `s` an exclusive, pinned, zeroed,
8-byte aligned 96-byte RAM span in the lower canonical half at or above
4096. Keep it mapped and private through success or containment, with no
concurrent calls, reset, DMA or other writers. All fields are little endian.

| Offset | Field |
| --- | --- |
| 0 | u64 state: 0 fresh, active tag, 255 failed, 256 complete |
| 8, 16, 24 | u64 epoch, remaining packed routes, binding (private until complete) |
| 32 | six u32 command words, in FIFO order |
| 56 | six u32 response words, cleared before each burst |
| 80, 88, 92 | original u32 PINGs for links 0, 2, 3. Offset 84 unused. |

1. `sdwStart(s, epoch, ping0, ping2, ping3)` takes a fresh nonzero epoch
   and complete zero-extended `MCP_SLAVE_STAT` snapshots. Each two-bit
   device field must be 0 (absent) or 1 (attached). No device 0,
   group/master/broadcast number, reserved or high bits. Require exactly
   one, two and two unicast devices respectively. Within each link the
   highest assigned number is examined first, not necessarily UID order.
2. A positive result below 255 is a software tag `(link << 4) | device`.
   The command words are Cadence READ opcode 2, device bits 27:24 and
   register bits 23:8, with SSP tag and write data zero. Only unpaged
   `SCP_DEVID_0..5` (`0x50..0x55`) occur. Bit 15 of each register address
   is clear. No page selection (`0x48/0x49`) or other write is needed.
3. The external adapter is responsible for matching exactly one outstanding
   burst and supplying fresh, ordered responses in `s+56`. Call
   `sdwTake(s, epoch, tag, irq, fifo, ping)` with that receipt, the same
   epoch and tag, and a current PING of that link. A clean `MCP_INTSTAT`
   needs IRQ and RX_WL, with only TXE and RX_NE optional. `MCP_FIFOSTAT`
   must be a u32 with RX_FIFO_AVAIL = 6. Every response requires ACK, no
   NACK, data in bits 15:8 and other bits zero. This intentionally strict
   subset rejects extra flags. Accumulate the ID most significant byte
   first, reject wrong or repeated identities, then consume one route.
4. Only **256** commits the complete map at `s+24`. Each link's assigned
   numbers must reconstruct its original PING exactly. The example returns
   `0x12126`. On **0** stop, ignore all commands and partial outputs, and
   quarantine until independent containment and a fresh session. An active
   failed receipt latches 255 and erases the map. Invalid spans and calls
   outside the required states cannot promise that update. Terminal states
   are not reusable. To signal timeout on an active request use `irq = 0`.

## Evidence and limits

The adapter is **not provided**. Assume already assigned, clocked links,
exclusive ownership, stability of assignments and identities throughout
one epoch, readable assigned-device ID registers, and the stated Cadence
layout. Require a clean FIFO, ordered six-word completion, external
deadlines and rejection of stale or competing traffic by the adapter.
The hardware response has no software tag. Rechecking a PING cannot detect
a detach and replacement with identical status. This is neither cold bus
enumeration nor proof of controller access, progress, timing or playback.

* [Linux v6.18 `cadence_master.c`](https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/drivers/soundwire/cadence_master.c?h=v6.18):
  `cdns_update_slave_status`, `_cdns_xfer_msg`, `cdns_read_response`,
  `cdns_fill_msg_resp`, `CDNS_MCP_*` and IRQ handling. Command/response
  base is **IP-relative**, not a physical address. SHA-256
  `a33438044c347a9c30560c88d7ae5665b06a7290eda7dee231ee35dc73d90df2`.
* Linux `7.3.6-arch1-2`, `include/linux/soundwire/sdw.h` (v1.1 numbering,
  status and MIPI ID table, class since 1.2), SHA-256
  `6d591b5a24fe4dcd29b58b49c402046f8c40c352f3a0b691b517f6b0e5df3736`.
  `sdw_registers.h` (v1.2 SCP addresses and paging masks), SHA-256
  `a8d67bb73e45506f66bb36bd3f8b54971eb807d1ebc6b90069b47fe502836e54`.

The [Form laws](SdwIdPlan.form) cover the PING scan, route and unicast
checks, exact command stores, receipt and byte gates, identity matching,
collision check, mask reconstruction and final commit under their stated
handler hypotheses. These are local trace and cut obligations, not a
proof that a physical adapter supplies the observations. The guest uses
synthetic words, all 2,048 attachment subsets, all singleton UIDs, swapped
amp ordering and faulted completions. No sound or personal input is used.
