# Jcode workspace jobs on Form OS

Use **one ordinary KVM VM per account** for trusted internal jobs. There is
no shared bank, `--pair`, TCG fallback, host workspace mount or TCP grant.
This is a worker behind Jcode's existing stdio protocol, not a broker or an
account authenticator. Keep customer execution on its existing boundary.

## Run a job

Use a non-root x86-64 Linux account with `/dev/kvm`, Landlock ABI 6 or later,
libseccomp, `/usr/bin/python3` 3.11+, Bash and the [listed tools](../fip/worker.py).
The temporary filesystem must allow execution. From a full checkout:

```sh
scripts/kernel/build.sh form-kernel
os=$PWD/.lake/serverless/form-os
"$os" check
cli=$PWD/.lake/jcode-worker/jcode
suite=$PWD/../solosystems-backend/infra/jcode-cloud/execution/tests/worker_protocol.py
jobs=scripts/kernel/tenant
python3 -IBS "$jobs/run_solo_proofs.py" "$os" "$cli" "$suite"
```

`cli` is the **guest payload**, not the host runtime. Supply the reviewed
portable Linux Jcode binary at that path or set `cli` to its absolute path.
The local cache is private, untracked and need not be executable. The
adapter copies the payload and checks its length and SHA-256 before boot.
The job client also pins the backend protocol helper before importing it.
See [worker.py](../fip/worker.py) and [test_bank_worker.py](test_bank_worker.py)
for both identities. A different release needs review, not a runtime override.

The job sends the pinned compiler and the transitive inputs of the startup,
boot and ingress proofs through Jcode `write` calls. It quotes the installed
monitor's BSS addresses using `/usr/bin/nm`. Guest Bash verifies the bytes
and runs `form --check`. Jcode `edit` then changes the private pipe
route to TCP in a disposable source file. Type checking must reject that
change independently at `spRouted` and `ogRouted`. The guest never executes
the changed code. This is a real workload, **not** an alternative to
independent publisher checks.

## Connect a single-account runtime

The parent creates a stable, dedicated, owner-only directory (0700), one
per authenticated account. Use a **canonical absolute path**, no symlinks.
Only `form.volume` and `form.pending` may exist there. Keep it out of the
checkout, boot temp directory, shared storage and other accounts' control.
Use local storage with cooperating `flock`, atomic rename and `fsync`.

```text
form-os worker /absolute/pinned-jcode /absolute/private-volume
```

Do not add VM flags. Attach distinct anonymous pipes for input and output
and keep diagnostics separate. For one trusted Jcode process the runtime
accepts a shell command. For example, after setting `os`, `cli` and `volume`:

```sh
worker=$(python3 -IBS -c 'import shlex, sys; print("exec " + shlex.join(sys.argv[1:]))' \
    "$os" worker "$cli" "$volume") || exit 1
JCODE_EXEC_WORKER="$worker" JCODE_EXEC_WORKDIR=/persist/project \
    /absolute/trusted-host-jcode-harness --cwd /absolute/empty-host-directory
```

Use only trusted operator paths. Never set a process-wide worker on a
multi-account runtime. Jcode routes workspace tools, not the whole runtime.
Give each parent a private `TMPDIR` and reclaim it after all children exit:
`SIGKILL` can leave the boot snapshot behind. The supervised offline test
below does this automatically. Pass no production credentials or account data.

* The fixed guest runs `jcode server exec-worker` as uid/gid 1000 in
  `/persist/project`. The Bash `/dev/tcp/127.0.0.2/1` syntax selects the
  guest **input pipe**, not a host network connection. No client frame
  supplies host flags, bindings or a volume. The host wrapper clears the
  child environment, closes extra descriptors and requires no-new-privileges,
  Landlock and seccomp. It refuses admission if setup fails.
* Each guest has one vCPU, 1280 MiB, 64 task slots, a 360000-tick limit,
  a one-hour wall limit, and separate 64 MiB input and output budgets.
  Budget the host separately, including temporary copies, VMs and storage.
* Close stdin and wait for successful exit for a clean checkpoint. Sync
  important files before a forced stop. Wait for the volume lock to clear
  before reopening. A lost reply has **unknown effects**. Never automatically
  replay it. Cancellation suppresses a reply but a Bash process can still
  write. Stop and discard a disposable volume when rollback is required.

## Evidence and limits

The [launcher gate](launcher.sh) checks the same pinned plans used by the
linked launcher. It [quotes](solo-cuts.awk) the inline v2 expressions, checks
positional headers and requires named native Form term receipts:

* [SoloSelect](SoloSelect.form) checks the first `--kvm` transition and mode
  preservation at every finite parser prefix. [SoloOption](SoloOption.form)
  checks one invocation for tasks, CPU 1, first volume, pipe input or ELF
  delegation. These require truthful initial reads, comparisons, numbers and
  option state. They are not a proof of the Python argument construction.
* [SoloJoin](SoloJoin.form) applies the [direct route](SoloRoute.form) and
  boot core at the resolved arguments and continuation. The [peer
  specialization](SoloBoot.form) and [no-scratch policy](SoloBootPolicy.form)
  are separately required. Given the stated local primitive contracts, only
  the ordinary volume and one VM with one CPU are needed up to first resume.
* [SoloPipe](SoloPipe.form) excludes the host TCP alternatives across finite
  input command histories after successful issue. [OctetPipe](OctetPipe.form)
  checks those plans again using mutable byte memory and bit observations,
  not an assumed intact marker. The [32-bit store](OctetGrant.form) establishes
  the marker. Neither 64-bit counter store can change it, even at an unaligned
  or wrapping base. [OctetStore](OctetStore.form) allows overlapping loads to
  see a mixture of old and new bytes.
* The [site quotation](solo-sites.awk) checks the seven Egress bindings and
  reads `ngGrants`, `ngPool` and `ngPoll` from the just-linked monitor.
  `ogLinked` checks the input history at those addresses. The [host frame](OctetHost.form)
  permits arbitrary writes in a 256-byte window at each of the stat and poll
  bases, plus the guest read destination region. Form proves both windows miss
  the marker. It still requires a separate guest mapping, faithful operations,
  host writes confined to the stated frame, and preservation by unrelated
  monitor actions. These input proofs require no quotient axiom.

These roots do not prove total isolation, post-resume correctness, host path
ownership, lack of timing channels, durability under power loss or a production
broker. Trust includes the operator, checked-out build tools and quotation,
installed adapter, host libraries, Linux, KVM, the guest supervisor and hardware.

```sh
python3 -IBS "$jobs/test_solo_contract.py"
python3 -IBS "$jobs/test_solo_worker.py" "$os" "$cli" "$suite"
python3 -IBS "$jobs/test_solo_registry.py" "$os" "$cli" \
    "$PWD/../jcode/target/release/jcode-harness"
```

The second test observes two real VMs, exercises all six workspace tools,
lock refusal, cancellation, loss with stdin open, a surviving peer, recovery
and clean reopen. The third uses the real host Registry with `NoopProvider`
in bubblewrap user, PID and network namespaces. It checks tool replies and
persisted guest edits against an empty read-only host workspace, not just the
harness exit code. It does not require the retired `ls` tool or the harness's
intentional invalid call to succeed. Neither test uses inference or a live broker.
