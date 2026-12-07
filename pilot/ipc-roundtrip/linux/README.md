# RV64 Linux pipe baseline

On x86-64 Linux with compatible Arch `qemu-system-riscv` 11.1.4 host libraries, Bash, curl, tar/zstd, unzip, GNU cpio and coreutils:

```sh
./fetch.sh && ./run.sh 256
```

No root, disk image, network device, or guest package installation. `IPC_CACHE` changes the download/build directory. `fetch.sh` pins the Debian installer kernel by version and SHA-256, the Arch QEMU and firmware packages by version and SHA-256, and the Zig compiler plus musl source by wheel SHA-256. `run.sh` checks the extracted QEMU and firmware and the kernel before booting. Inspect `serial.txt` in each printed artifact directory for the full serial transcript, including firmware configuration and kernel command line.

The initramfs contains a single static executable. PID 1 forks and drops the child's groups, GID and UID, sets no-new-privileges, then the child runs the separate isolation negative control followed by the sibling workload. The negative control's intentional SIGSEGV is expected. The measurement is in `workload.c`'s initiator, after READY and before closing any endpoints. READY is a user protocol handshake, not proof that the responder was already blocked in `read` at the instant the initiator began. UID separation from PID 1 is not separation into different UIDs between peers. The control checks ordinary direct memory isolation, not exclusion of every Linux debugging interface.

## Observed, not proved

Three cold boots of Debian Linux `6.12.38+deb13-riscv64` (Debian 6.12.38-1), OpenSBI v1.8.1, QEMU 11.1.4 TCG, `virt`, one `rv64` hart, 256 MiB, default guest interrupts, `-icount shift=0,align=off,sleep=off`. Each completed all 256 byte values with status 0, and the negative control reported a peer write fault with the owner byte unchanged. No rejection or discarded samples.

| Run | `rdtime` delta for the entire 256-round-trip batch (10 MHz virtual timer ticks) |
| --- | ---: |
| 1 | 58498 |
| 2 | 73187 |
| 3 | 73172 |

All three builds had identical SHA-256:

```
b8109c8fc7c605f2810c04d115ff6d70ce4a389a689e9712464df12a8a2aea85  init
fb9db1900eb9ae1164ed672592f886ae82b5554045c761a02808ef1ff9bbc370  initramfs
852e7b2a21483adb435777257627b39b955f1edab4196b8c5b4b419fb03bed25  workload.c
447132fe797c544f478245fae3407b365a0d040fa6a16bfcb31fc23f99f133ce  linux-isolation.c
```

**Not a retired-instruction baseline for the contract.** The batch includes user loop and library overhead and virtual time spent elsewhere on the hart. It is neither physical elapsed time nor exact instruction retirement between specified syscall boundaries. No Linux lower bound, physical cycle bound, or speed ratio follows. The difference between repeated boots is visible even with identical artifacts. No changes to production interfaces or trusted assumptions.
