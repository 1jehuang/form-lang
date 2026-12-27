# Native applications for Form OS

A **Form-isolated process (FIP)** is a scheduled Form component with private
state and explicit channels. A group runs as **one user-mode process** in
Form Kernel. Its members share an address space, not an unrestricted heap.
Only the runtime can turn handles into pointers. Ordinary Linux executables
remain separate processes. This is a development environment for trusted
builds and public inputs, not a desktop distribution or a hostile-tenant sandbox.

## Boot an application

Use the [kernel prerequisites](../../../docs/RESIDENT.md#linux-applications)
and an executable temporary directory. From the full checkout:

```sh
scripts/kernel/build.sh form-kernel
os=$PWD/.lake/serverless/form-os
"$os" check
"$os" list
printf 'hello 42\n' | "$os" upper mask                  # HELLO ##
printf 'one\ntwo\n' | "$os" run 2:first upper            # ONE
printf '++?-7-!x\n' | "$os" call 3:counter               # 1221760?
printf '\013\010\017\017\022\050\004' | "$os" 4:keys 2:first upper  # HELLO
```

`form-os` is a small trusted host adapter. It snapshots nine sibling files
in a fresh private directory, checks their combined digest, then boots the
admitted `form-fip` ELF as `/init`. The stamp binds the launcher `form-kernel`,
the supervisor `form-kernel.elf` and the application `form-fip` to their
`.work` and `.model` files, with prefixes `form-kernel.host`, `form-kernel`
and `form-fip` respectively.
The normal publisher checks that combination before installing the adapter
last. `check` verifies consistency with the installed adapter, not a signature,
a new proof run or protection from someone who can replace the adapter too.

For a trusted internal Jcode job use
[`form-os worker JCODE VOLUME`](../tenant/WORKER.md). It uses live private
pipes and one ordinary KVM VM per account, not a FIP group. It accepts no
VM options. `worker` is reserved, not an installable program name.

For the batch modes pass VM options **before** the command. Use `--kvm` or `--tcg` to require a
backend, `--memory 256` for 256 MiB and `--help` for other limits. Piped
or redirected stdin is captured before boot. On a terminal use `--stdin`
and end input with EOF. This is batch I/O, not a live device connection.

* **Stream:** `[run] [[1-4]:APP ...]`. Use bare names for weight 1. Zero
  to six programs run between a source and sink. With no programs, copy
  input. `relay` passes through. `upper`, `lower` and `rot13` transform ASCII
  letters; `mask` maps digits to `#`. `stage` prints the total byte count plus
  LF. `first` keeps the first line, including its LF if present, and drains
  the rest. It can shrink a held buffer but never extend it.
* **Virtual input:** `keys` translates one event per byte. Low seven bits
  4–29 select letters (bit 7 shifts to uppercase), 30–39 give 1–9 and 0,
  40 is LF, 42 backspace, 44 space, otherwise `?`. This is a userspace
  driver for this event format, **not** hardware access, USB or DMA.
* **Service:** `call [WEIGHT:]counter`. A client sends one request buffer at
  a time, awaits a reply of the right kind (data or EOF), and forwards it to
  a sink. The service can only send back to the client. It has no input,
  output or new-buffer grant. Its private decimal digit starts at zero on
  every boot and persists across chunks. `+` and `-` wrap, `!` resets,
  digits set, `?` reads. These emit the resulting digit. LF passes through;
  other commands emit `?`.
* **Compatibility:** `linux [bindings] -- /absolute/guest/command [args...]`.
  Use explicit `--env`, `--file`, `--dir`, `--tree` or `--elf` bindings. Unlike
  native mode this starts an ordinary guest program. The admitted group
  is also supplied as `/bin/fip`. For example, both copies of `cat` and
  the shell below run outside the group; the two transforms run inside it:

```sh
printf 'abc42\n' | "$os" linux --elf /usr/bin/cat /usr/bin/cat -- \
    /bin/sh -ec 'cat | /bin/fip upper mask | cat'       # ABC##
```

No fallback admits a Linux file, an executable path, or a user-supplied
function pointer to a shared group. The original low-level `form-kernel`
interface still works unchanged. Running `form-fip` directly executes the
ELF **on the host** for trusted testing, not inside a VM.

## Ownership, scheduling and failures

* Eight fixed slots. The scheduler calls one actor at a time, on that slot's
  16 KiB stack. Its only argument is an integer continuation (initially 1).
  Return a nonzero value to yield or 0 to stop. Only the supervisor can set
  the active slot. No actor gets a raw pointer or chooses a caller identity.
* Each slot has 32 private 64-bit words, one held buffer and a one-message
  inbox. Sixteen 64 KiB buffers are reserved up front. Sending swaps backing
  addresses, publishes length and sender, and revokes the sending handle.
  Taking swaps again and issues a fresh handle. This avoids copying **on
  handoff**, not during input, output or initialization. Serial numbers
  cannot wrap or reset on restart. The owner can write its own bytes; a
  higher priority cannot take them or read the old contents of a new span.
* `fipPost` on a full inbox leaves the handle with its owner. `fipRecv` on
  an empty inbox returns 0. Return the retry continuation: the scheduler
  skips the blocked actor until the condition changes. A dead destination
  wakes the sender to report failure. A **nonzero handle** of length zero
  means EOF, not a wait. A blocked retry costs no additional turns while
  asleep. A scheduler pass with no work retires any still-waiting slots.
* The operator selects 1–4 consecutive turn opportunities per slot in each
  round. Eligibility is rechecked on each turn. A weight changes neither
  permissions nor total fuel. The public roster allows 1,048,576 charged
  turns per slot, no restarts. The test supervisor exercises limited restart.
  A turn is **not** an instruction count or deadline: a large byte-at-a-time
  job can exhaust fuel, and a blocking I/O call can stall the entire group.
* A stale handle, illegal destination, invalid access, wrong reply kind or
  failed I/O causes a sticky fault. The supervisor revokes pending and held
  messages and clears the actor's stack and private words. Other actors may
  continue. Buffer tails are inaccessible, not promised physically erased.
  Prior sends and output are not transactional.

On native runs, status 0 is a clean stop, 1 an unrecovered fault (including
exhaustion), 64 invalid usage and 75 a stall with no previous fault. An
earlier fault takes precedence over a stall. The host adapter refuses a
mismatched image with 126. VM/host failures have their own error paths.

### What can a checked program still do?

The example [dishonest service](test/dishonest/) passes the **same** basic
admission as other supplied services. As a regression, we separately install
it as `fixture`. Both VM backends run these cases:

| Input | Attempt | Output | Exit |
| --- | --- | --- | ---: |
| `Liar` | Modify an authorized reply | `Xiar` | 0 |
| `E` | Send a false EOF in place of data | none | 1 |
| `D` | Drop the request and wait forever | none | 75 |
| `F` | Bypass the client and send to the sink | none | 1 |
| `S` | Yield repeatedly without replying | none | 1 |

Confinement cannot prove honesty, confidentiality of allowed outputs, or
that two protocols fit together. A service may lie within an authorized
message, reveal information to its intended recipient or waste its budget.
Even correct programs can wait on each other. Round order prevents skipping
a slot when turns return; it does not infer the best priority, solve priority
inversion, guarantee delivery or provide parallel execution. Shared runtime
bugs, machine faults and timing channels are outside the isolation claim.
Use separate protected processes for code not suitable for this model.

## Install approved programs

An installation starts from the standard publisher's trusted output. It
rebuilds **only the userspace group**, checks the new linked image, and
publishes a new directory without overwriting a previous installation.
Each of the four replaceable slots may appear at most once. Supply all
wanted replacements together. From the repository root:

```sh
fip=scripts/kernel/fip
out=$(mktemp -d)/apps
"$fip/install.sh" "$out" \
    stage=title "$fip/initial" 0b3132069396adb70975c90a63f1c0a232776c7f5e08912dfac4c554db2872bf \
    tool=redact "$fip/redact" fb8c8fdde20b44dce03cca54f803a7f0e572792332e19c48b5b03576d9bdda67 \
    keys=keypad "$fip/keypad" 38d640bc18ef905517057304190d7d9b33c1b913a5e979a89d52975b7fcc6004
"$out/form-os" list
printf 'hello there\n' | "$out/form-os" title          # Hello there
printf '\002\003\012' | "$out/form-os" keypad            # 23
printf 'abc\n' | "$out/form-os" redact                 # ***
```

Labels are local to `form-os`. They begin with a lowercase ASCII letter,
use only lowercase letters, digits and hyphens, and have at most 31 bytes.
They cannot collide with commands or other programs. Inside compatibility
mode the static `/bin/fip` uses the **canonical** slot names `stage`,
`first`, `keys`, `call counter` for the installed implementations.

### What the build approves

[build.sh](build.sh) pins both the SHA-256 of the complete stock profile
and the expected architecture contract. For a stock build, `admit.awk`
requires the exact final `contract` line, with nothing after it. `link.sh`
passes both pins and the ordered module list to Form's `--assembly-set`.
Updating the profile digest alone cannot approve a different contract.

For an installation with replacements, the build keeps an intact stock
snapshot. It removes the footer **only from the working profile**, checks
each package snapshot against the operator's digest and replaces just the
corresponding module stanza with the reviewed four lines. The policy rejects
a contract footer in this composition. Form checks the full stock group
(including the outgoing actors) against both pins, then checks the composed
group against its own profile digest without claiming the stock contract.
Both runs use the same compiler and ordered module list. Before assembling
each unselected module, the linker requires its `.s` file to match the stock
output byte for byte. This compares assembly, not addresses after linking.

The operator must obtain the digest from a trusted review. It identifies
package bytes, not their author or behavior. The build scripts and their
embedded approvals are trusted inputs, not an independent signing service.

### Write a package

Copy [initial](initial/) (Stage), [redact](redact/) (Tool), or
[keypad](keypad/) (Keys). A Reply package follows the same layout but
answers the requester at slot 1. Submit exactly the three relevant regular
files below, each at most 64 KiB of printable ASCII and LF. The operator
reviews and approves their combined digest. The loader does not execute
package scripts or load certificates dynamically.

1. `AppStage.form` implements only `runStage pc`. Substitute `Tool`, `Keys`
   or `Reply` consistently for other slots. Use at most 128 non-comment
   body lines, forward branches and scalar expressions. No direct memory,
   globals, raw instructions, loops, recursion, division or unrestricted I/O.
2. `StageProof.form` imports only [FpAdmission](FpAdmission.form), states the
   exact continuation-passing plan `Plan_runStage` and proves
   `confined_runStage`. The fixed interpreter visits **both** sides of
   conditionals; direct effects cannot hide in an apparently dead arm.
3. `Stage.profile` gives the four mandatory lines: module pin, procedure
   signature and effect bounds with callees in order of first use, flow,
   and the fixed confinement proposition with one `gateN` for each callee
   of arity N. Supplying a replacement changes the slot's behavior, not the
   interpreter, its authority or the runtime. The stock programs have
   additional behavioral laws not imposed on arbitrary replacements.

| Permitted gate | Meaning |
| --- | --- |
| `fipSelf` / `fipSender` | Current ID / source of held message, or 0 if none |
| `fipGet i` / `fipSet i x` | Read or write a private word at index 0–31 |
| `fipHeld` / `fipRecv` | Current handle / take a message or arm a receive wait |
| `fipNew n` | Zero-filled span, 0–65536 bytes, only if empty; unavailable to Reply |
| `fipLength t` / `fipTrim t n` | Length / shrink the held span, never grow it |
| `fipPeek t i` / `fipPoke t i x` | Read / write one byte in bounds |
| `fipPost t id` / `fipDrop t` | Transfer to an authorized peer or park / relinquish |
| `fipTake` / `fipSend t id` | Polling variants, do not park on empty / full |

For a **review** only, work in a disposable directory. For example, for
Stage (the last module), set `pkg` to the edited package. If Form reports
a changed source closure, review the actual diff before updating the module
line in **your package**. A new digest does not itself grant admission.

```sh
fip=$PWD/scripts/kernel/fip
form=$PWD/form
pkg=$fip/initial
review=$(mktemp -d)
cp "$fip"/*.form "$review/"
cp "$pkg"/AppStage.form "$pkg"/StageProof.form "$review/"
sed '/^module AppStage /,$d' "$fip/FipProfile.form" >"$review/FipProfile.form"
cat "$pkg/Stage.profile" >>"$review/FipProfile.form"
(
  cd "$review" || exit 1
  p=$(sha256sum FipProfile.form | cut -d' ' -f1)
  mods=$(awk '$1 == "module" {print $2}' FipProfile.form | paste -sd' ' -)
  "$form" --proof-frame AppStage.form stage.bin --architecture "2:$p $mods"
)
(cd "$pkg" && sha256sum -- AppStage.form StageProof.form Stage.profile | sha256sum)
```

Pass the reviewed package digest from the last line to `install.sh`. Only
the full build checks confinement, the profile, linked rows and veneer
together. For isolated ELF development, `bash scripts/kernel/fip/build.sh OUT`
uses the same linker. Never replace one file in a sealed installation.

## Evidence and limits

* The default [profile](FipProfile.form) pins 27 modules. All 63 generated
  procedures have architecture-v2 flow plans, with 11 loop cuts, 88 law
  entries and 13 confined actor procedures (including scalar helpers).
  The [policy adapter](admit.awk) checks authorized callees, no backward
  actor branches, no direct effects and an acyclic dispatch stack bound
  (4,896 bytes of 16 KiB assuming at most 120 eight-byte slots per frame).
* [FpOwnership](FpOwnership.form) proves retention and distinct backing
  addresses for finite prefixes of the handoff transitions, starting from
  a distinct allocation. [FpRound](FpRound.form) proves the ordered 1–8
  visit pattern on the actual scheduler cuts; [FpQuantumLaw](FpQuantumLaw.form)
  bounds the opportunities per visit. These and the access, wake, routing
  and retirement laws require faithful word, memory, branch, loop and call
  observations, serialized transitions, returning callees and the stated
  allocation and I/O assumptions. They are not one unconditional theorem
  about every x86 execution. Stream contents are also tested empirically.
* [link.sh](link.sh) uses checked Form assembly emission and requires a linked
  proposition per generated row (1,145 in the standard group). It checks
  the remaining 87 startup, stack-pivot, syscall and exit bytes, including
  both relative calls, against [FpVeneer](FpVeneer.form). Byte identity is
  not a proof of all instruction semantics. Trust includes the checker and
  lowering, build and quotation tools, host adapter, ABI, veneer, operating
  system, loader and hardware. Use a stable trusted checkout and tools.

## Reproduce the checks

After the normal build, with Python 3 and a C compiler (static libc for the
optional benchmark; test C is never linked into the product):

```sh
python3 -IB scripts/kernel/fip/test/test_admission.py
python3 -IB scripts/kernel/fip/test/test_os.py --kvm --tcg
python3 -IB scripts/kernel/fip/test/test_fip.py --kvm --tcg
python3 -IB scripts/kernel/test_linked_bytes.py LinkedBytes.test_publisher
python3 -IB scripts/kernel/fip/test/memory.py "$PWD/.lake/serverless/form-fip"
python3 -IB scripts/kernel/fip/test/test_fip.py --kvm --bench 11 --cpu 3 >timing.json
```

Choose available backends and an allowed CPU. The negative suite covers
115 paired code-and-plan corruptions with new test pins, a separate
skipped-slot check, hidden effects, changed adapters, package rejections,
all 87 raw bytes, guest entry PC, a generated instruction and data segment
permissions. The [late-write package](test/late-write/) can send `A` but
cannot overwrite it afterward: the sink receives `A` and the group fails.
The test-only supervisor also exercises a restart, fuel exhaustion, forbidden
output, stack clearing and 200,000 successful sends. See the [historical
measurements](MEASUREMENTS.md) for the benchmark limits.
