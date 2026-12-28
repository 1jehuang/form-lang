# Form Workbench: a returning x64 UEFI application

This program starts at the firmware entry point, reads the console, runs
work on firmware processors, paints and checks pixels, and can inspect a
primary partition table. It does not require a particular hypervisor ID.
It does **not** exit boot services, start the Form supervisor, modify boot
variables, or issue disk writes. It is not a substitute for a working boot
entry, a physical laptop qualification or an installer.

## Build without installing

In an empty directory on a local filesystem that supports hard links, run
this from a trusted full checkout (replace the path). No VM is needed to
build. Use the normal Form build tools, Python 3, GNU binutils and the
Clang/LLVM PE tools.

```sh
python3 -B /path/to/form-lang/scripts/xps/workbench.py
```

The result is a 20,480-byte `FormWorkbench.efi` in the current directory.
The builder checks the complete image before creating that name. It will
not replace an existing file or follow a destination symlink. This unsigned
image has no installation step. Keep the working ESP, boot order, Secure
Boot settings and recovery path intact.

## What runs

* **C** reads the checked ACPI 2.0 RSDP, XSDT and MADT chain and compares
  enabled processor IDs with PI MP Services. The application requires one
  BSP and a stable set of 1–64 enabled processors. With multiple CPUs,
  blocking StartupAllAPs dispatches the APs; each uses WhoAmI to select its
  own rows. The BSP renders its band after the join. This is not an OS
  scheduler, an interrupt controller or suspend/resume.
* **V** changes the palette. Each render requires a reply for every CPU
  and 128 rows in total. The program uses GOP Blt in the current mode,
  saves the lower-right 256×128 rectangle, writes and reads back the image,
  checks the color bytes and attempts to restore the prior pixels on exit.
  It does not program an Intel execution engine.
* **D** starts a new read, invalidating the old table. With a suitable
  firmware NVM Express Pass Thru interface it uses the first reported
  namespace, Identify and blocking Read commands. This is firmware-owned
  transport, not an OS-owned queue. The tested sector sizes are 512 and
  4,096. Only stage 8 enables **P** to enumerate in-range, nonempty slots
  in a 128-entry, 128-byte-per-entry primary GPT. It checks header and array
  CRCs, not overlap freedom, backup GPT or filesystem integrity. It prints
  geometry, not partition labels or identifiers. No verified table is
  reported when the device is absent or validation fails.
* **Q** or Escape returns. The menu allows at most 16 nonzero commands
  and 500 polls with a requested 20 ms stall on a not-ready result. These
  are call bounds, not timing or progress guarantees about firmware.

## Verification and observations

[DeskFirmware](../scripts/xps/DeskFirmware.form) binds 15 modules to the
version-2 architecture checker. CoreMap and NvmIdentify reuse the existing
[device implementations](XPS-LINUX.md#hardware-protocol-code-in-the-comparison)
with only the profile name changed in private staging. The normal builder
checks 1,189 work rows and 1,140 linked propositions. It compares the
17,166 executable bytes of the PE with its linked ELF twin, the read-only
message table, the single address relocation and the whole-image digest.
The 212-byte x64 calling-convention bridge is reviewed raw code, pinned
both in the compiler and in the independent assembly/byte checks. The
proofs connect the stated laws and flows to these programs, not to an
arbitrary implementation of the UEFI services. Firmware must provide the
claimed interfaces, readable stable tables, usable stacks, truthful
processor identities, coherent buffers and synchronous completion.

From the root of the checkout:

```sh
python3 -B scripts/xps/test_workbench.py
python3 -B scripts/kernel/test_raw_footprint.py ./form
python3 -B scripts/xps/compare.py
```

The first two suites check source changes with refreshed closure hashes,
raw adapters including aliases, linked-code corruption, PE sections and
relocation, and strict console receipts. The [comparison](XPS-LINUX.md)
builds the application once. Five memory routines from that build also
run under both guest kernels with independent test inputs. In the
`uefi_workbench` tests the application itself boots under disposable OVMF
with the TCG identity withheld. The observed good cases had four vCPUs
and 512-byte LBAs, or one vCPU and 4 KiB LBAs; both listed slots 1 and 127.
Absent NVMe, a corrupt header and a corrupt array stopped at stages 0, 5
and 7 respectively. Each test requires a second disk query, video and CPU
results, the return to the firmware menu and unchanged test media. No
physical XPS has been tested by these runs.
