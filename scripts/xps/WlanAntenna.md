# SC-A/WH-B antenna configuration, core 107

[WlanAntenna](WlanAntenna.form) supplies three internal stages of the
[second-load runtime prefix](WlanRuntime.md). It programs no channel and
never sends a wireless frame. The wire and ordering references below are
[Intel iwlwifi in Linux v7.3.6](https://github.com/gregkh/linux/tree/v7.3.6/drivers/net/wireless/intel/iwlwifi).

## NVM changes the second PHY command

`iwl_get_nvm` in `iwl-nvm-parse.c` takes the TX and RX masks from separate
LE32 fields. `mld/mld.h` (`iwl_mld_get_valid_tx_ant` and RX counterpart)
intersects nonzero NVM masks with firmware capabilities, and may further
intersect a user override. This subset requires no override, both A and B
in the firmware, no other chain, nonempty NVM masks sharing a chain, and
zero filters. Other inputs are refused or outside the caller contract.

`scAntPhy` reuses the [v3 PHY stager](WlanPhy.form) on an unpublished
slot. As in `mld/phy.c:iwl_mld_get_phy_config` and `fw/file.h`, it keeps
all non-chain bits, projects TX at bits 16..19 and RX at 20..23, and
intersects that mask with the actual SKU. This precedes the only ordered
release of slot 1. Neither calibration triggers nor filters are taken from
an external packet. The [pinned image](device_replay.py) (build
`107.1b444747.0`, SHA-256 `c698043b387d08614bbc0c8c7ecd311f92c517e1fd9c14e5afaadff2537b686a`)
has PHY_SKU `0x00330018`. The synthetic probe reply TX=A, RX=A|B makes
it `0x00310018`, not a prediction of the physical laptop's policy.

## One required radio command

`mld/fw.c:iwl_mld_config_fw` calls diagnostic setup before
`iwl_mld_send_tx_ant_cfg`. This Q0-only subset sends **no** debug token
and makes **no** shared-memory query. The former is conditional in
`fw/dbg.c:iwl_fw_disable_dbg_asserts`, the latter is best-effort in
`fw/smem.c:iwl_get_shared_mem_conf`. Require a platform and firmware that
permit their omission. The antenna command is checked for failure by MLD
and is the first required configuration command in this prefix. No other
HCMD may have consumed slot 2. BT coexistence, SoC latency, regulatory and
thermal policy, additional queues, RSS, scan configuration, power and MCC
are not implemented here.

After the matching PHY reply and INIT_COMPLETE, `scAntPost` checks
CMD_VERSIONS for `LONG_GROUP` 1, command `0x98`, command version 1,
notification version 0. These are observed in TLV 48 of that exact image.
`iwl-trans.c:iwl_trans_send_cmd` converts the command to `DEF_ID` for the
wide-header transport. The header version byte is **zero**, not the TLV
payload version. See `fw/api/{commands,cmdhdr,config}.h` and
`pcie/gen1_2/tx-gen2.c:iwl_pcie_gen2_enqueue_hcmd`.

| Location | Little-endian bytes or fields |
| --- | --- |
| `a+0xb080` | `98 01 02 00 04 00 00 00` (command, group, Q0 seq 2, length 4, reserved and version) |
| `a+0xb088` | LE32 TX mask matching the issued PHY, not the RX mask |
| `a+0x3200` | Zeroed 256-byte TFH slot, one TB, length 12, LE64 address `dma+0xb080` |
| `a+0xd038` | `0x100030002` pending, `0x200030003` only after successful IRQ completion |

The sixth RX loan still cannot publish an eight-entry refill batch.
`scAntRx` requires valid single-packet Q0 framing and the full solicited
header `0x00020198`. The stricter header check supplements sequence-based
reclamation (`pcie/gen1_2/tx.c:iwl_pcie_hcmd_complete`). `mld/hcmd.h`
requests no response SKB here. Do not assume a payload status layout or
claim proof of RF settings from a **transport** completion. A zero recycle
return alone is ambiguous, so the caller also needs the observed consumer
and refill indices 6 and 70 before retirement.

[Form laws](WlanAntennaPlan.form) constrain the actual mask operation,
version refusal, header, descriptor and pending state order, and checked
reclamation. [Guest vectors](WlanAntenna.inc) cover all 25 mask pairs in
`0..4`, alternate command ABIs and a dirty command slot. The runtime
vectors additionally exercise the actual serialized BAR and RX paths.
