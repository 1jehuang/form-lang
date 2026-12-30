# Single-account Form sandbox for Jcode

**Offline candidate, disabled by default.** The operator pairs one dedicated
Linux/KVM host and one retained encrypted EBS disk with one account. Only the
VM is disposable. Existing Fargate accounts stay on their own route. The paired
broker runbook is `solosystems-backend/infra/jcode-cloud/form/README.md`.
See the [offline qualification record](QUALIFICATION.md) for tested pins and gaps.

## What is committed

`jcode-sandbox-worker-v1` is a forced SSH command, not a login shell. The
[host gate](serve.py) checks the installed policy, identity from OpenSSH,
mounts, resource limits and release before connecting the pinned `form-tenant`
stream monitor to the [controller](controller.py). Multiple channels of the
same authenticated device share one writer. Each initial probe, tool or hook
starts a new one-vCPU, 1280 MiB KVM guest on a **staging copy**. Health-only
probes after admission check the channel, not the guest or filesystem.

The guest runs as 1000:1000 in `/home/jcode` (backed by `/persist/project`).
The host SSH user is 10001:10001. The networkless `form-kvm-v1` profile has no
GitHub relay, no guest background jobs and no host workspace mount. Supported
tools: `read`, `write`, `edit`, `apply_patch`, `agentgrep`, `bash`. The serialized
guest vault payload is at most 64 MiB, **not** the capacity of the EBS disk.
The per-operation 600 s deadline includes queueing. Per channel the controller
allows 16 pending operations, 4096 frames, 4 MiB per request and 8 MiB per reply.

The controller checks a matching terminal reply, EOF and successful guest exit,
then syncs and atomically replaces the checkpoint and syncs its directory before
replying. A tool error can still have effects. Cancellation processed before
commit discards staging even after a guest `sync`. Sending cancel can race
commit. **Loss after rename has unknown effects. Never automatically replay a
tool.** The [raw worker](../kernel/tenant/WORKER.md)
alone does not provide this commit boundary. The [Form proof](../kernel/fip/SandboxGate.form)
checks the extracted decision table, not Python, physical storage durability,
the SSH service, host OS, KVM, hardware or complete hostile-tenant isolation.

## Reproduce the offline gate

Start in the Form repo with local sibling backend and Jcode checkouts. Use an
ordinary x86-64 Linux KVM user, not root. Require a private executable scratch
filesystem, Bash, native build tools, Python 3.12+ for the network namespace
fixture, OpenSSH client/server, bubblewrap, unprivileged user namespaces,
iproute2, Landlock ABI 6+, libseccomp, systemd user units with delegated cgroup
v2 controllers and `memory.peak`/`pids.peak`. The fixture assumes a merged `/usr`
layout like the tested Arch Linux system. Use synthetic data and disposable
keys only. Do not import an account home or use a cloud credential.

The kernel and host control code have **different** source revisions. Build a
fresh archive of the kernel approved by [build.py](build.py), not an arbitrary
branch tip. Provide the pinned portable guest CLI and a trusted host NoopProvider
`jcode-harness`. Never execute the guest payload on the host. Changes to the
compiler, native sources, monitor, guest CLI or protocol fixture require review.

```bash
set -euo pipefail
umask 077
base=$(mktemp -d "${JCODE_SCRATCH_DIR:?}/form-qualification.XXXXXXXX")
export TMPDIR="$base"
kernel=$base/kernel
release=$base/release
cli=$PWD/.lake/jcode-worker/jcode
execution=$PWD/../solosystems-backend/infra/jcode-cloud/execution
suite=$execution/tests/worker_protocol.py
harness=$PWD/../jcode/target/release/jcode-harness
mkdir "$kernel"
git archive 9c62213ccff60034b698cc311a2f5b45455f2b22 | tar -x -C "$kernel"
(cd "$kernel" && bash scripts/kernel/build.sh form-kernel)
os=$kernel/.lake/serverless/form-os
"$os" check | tee "$base/kernel-receipt"
jobs=$kernel/scripts/kernel/tenant
python3 -IBS "$jobs/test_solo_contract.py"
python3 -IBS "$jobs/test_solo_registry.py" "$os" "$cli" "$harness"
python3 -IBS "$jobs/test_solo_worker.py" "$os" "$cli" "$suite"
python3 -IBS scripts/sandbox/test_controller.py
python3 -IBS scripts/sandbox/test_package.py
python3 -IBS scripts/sandbox/test_host.py
python3 -IBS scripts/sandbox/build.py "$kernel" "$cli" "$execution/worker.py" "$release" | tee "$base/receipt"
pin=$(awk '/^Form sandbox release SHA256: / {print $5}' "$base/receipt")
test "$pin" = "$(sha256sum "$release/SHA256SUMS" | cut -d' ' -f1)"
(cd "$release" && sha256sum --strict -c SHA256SUMS && ./form-os check)
python3 -IBS "$jobs/test_sandbox_gate.py" "$release/form-sandbox"
python3 -IBS "$execution/tests/worker.py" "$release/form-tenant"
python3 -IBS scripts/sandbox/stage_host.py "$release" "$pin" "$(printf 'a%.0s' {1..64})" \
  vol-12345678901234567 "$base/disabled-fixture"
test -f "$base/disabled-fixture/etc/form-sandbox/drain"
```

`pin` above is a local build receipt, **not independent approval**. Preserve
the exact source revisions, input and output digests, machine proof log and
test results outside the candidate. Recompute the manifest against an approved
digest before use. Do not edit a sealed directory or install the synthetic overlay.

Run the load test in a fresh limited unit. Both synthetic hosts, the clients
and eight SSH channels share this one test budget. It checks overlapping KVM
VM/vCPU descriptors, account separation, cancellation after guest sync, SSH loss,
drain, device turnover, backup and cold restore. The last cold read checks every
append exactly once and the expected checkpoint generation. Reported response
times include queueing and client read order, not a production latency target.

```bash
systemd-run --user --quiet --wait --pipe --collect --same-dir \
  -p CPUQuota=200% -p MemoryHigh=2560M -p MemoryMax=3G -p MemorySwapMax=0 \
  -p TasksMax=256 -p NoNewPrivileges=yes -p LimitCORE=0 -p UMask=0077 \
  -p RuntimeMaxSec=3000 /usr/bin/env -i PATH=/usr/bin:/bin JCODE_SCRATCH_DIR="$base" \
  /usr/bin/python3 -IBS scripts/sandbox/test_release.py "$release" "$pin" "$suite" \
  --check-limits --channels 8 --writes 259
```

In an independent trusted Jcode checkout with dependencies already cached, run
`cargo test --locked --offline --lib -p jcode-app-core --no-default-features --no-run`.
Use the absolute `Executable unittests` path as `GATEWAY_TEST`. From Form:

```bash
(
  wd=$(mktemp -d "$base/rust.XXXXXXXX")
  cd "$wd"
  env -i PATH=/usr/bin:/bin HOME="$wd" TMPDIR="$wd" JCODE_HOME="$wd/.jcode" \
    JCODE_TEST_SESSION=1 JCODE_NO_TELEMETRY=1 unshare -Urn -- /bin/bash -ec \
    'ip link set lo up; exec "$1" --test-threads=1 serverless_runtime::sandbox::' _ "${GATEWAY_TEST:?}"
)
python3 -IBS scripts/sandbox/test_gateway.py "$release" "$pin" "${GATEWAY_TEST:?}"
```

The Rust test exercises mobile and mixed-device turns, wrong host pins, real
SSH, cleanup and reconnect on an isolated loopback. Both acceptance fixtures
replace EIC with a disposable authorized key and replace root-only preflight
with a synthetic account. They do not test live EC2, privileged systemd socket
activation, Nitro, IAM, D1, a production gateway, inference or an actual phone.

## Host preparation gates (separate operator authorization required)

1. Qualify a patched, immutable x86-64 OS with KVM, the running kernel and
   cgroup controls above, `/usr/bin/python3` 3.11+, glibc `renameat2`, the
   [guest tools](../kernel/fip/worker.py) including `ln`, libraries, OpenSSH
   supporting the [exact policy](host/sshd_config), and the EIC helper at its
   configured path. Review these dependencies separately: they are not all in
   the release digest. Do not bake a host key, user data or cloud keys into an AMI.
2. After independent approval, use `stage_host.py RELEASE SHA256 ACCOUNT_SHA256
   VOLUME_ID NEW_DIRECTORY` with verified real pins. Copy the overlay contents
   root:root, preserving modes, to the approved host filesystem. Keep trusted
   ancestors root-owned and not group/world writable. Check `/etc/form-sandbox/host`
   and keep `/etc/form-sandbox/drain` present. Staging creates no key, volume,
   registration or listener. Never install the test entrypoint.
3. Configure `jcode` UID/GID 10001, home `/opt/form-sandbox/release`, login shell
   `/opt/form-sandbox/release/ssh-gate`, KVM access, no usable password or other
   login route. Confirm the OS permits EIC public-key authentication with PAM
   off. Generate a unique host Ed25519 key on first boot and verify its public
   key through the trusted provisioning channel. Disable other SSH listeners.
4. Verify the approved EBS ID and account, encryption, single attachment and
   actual whole-device NVMe serial (volume ID without the hyphen). Use ext4
   with `nodev,nosuid,noexec` at `/var/lib/form-sandbox`. Never use Linux device
   enumeration order. Only format a separately confirmed unused disk. Keep its
   filesystem root root-owned and use the preparation procedure below for `state`.
5. Verify tmpfiles, [mount](host/workspace.mount.in), [socket](host/form-sandbox.socket),
   [per-connection service](host/form-sandbox@.service) and [slice](host/formworker.slice)
   with no overrides. Require a private executable 512 MiB tmpfs per connection,
   only `state` writable on EBS, no swap, enforced slice limits and NoNewPrivileges.
   Validate reboot, device disappearance and real socket activation while the
   broker row stays disabled. Follow the broker runbook for canary approval, local
   drain removal and enabling the row last. A successful local run is not approval.

## Stopped-volume provisioning and disaster recovery

Operate offline under the service identity on canonical absolute paths. No
customer SSH session performs these steps. Use independently authenticated,
read-only release tools. Never run `init` on an existing or lost workspace.

* **New account only:** on its new mounted disk create an empty private preparation
  directory owned by 10001:10001 mode 0700. As UID 10001, use
  `python3 -IBS "$release/volume.py" init "$prep/state" "$account"` once. Require
  generation 0. For a replacement use the restore procedure instead.
* **Drain before backup:** disable broker admission, put the root-owned drain
  sentinel in place, then quiesce and stop the socket and service instances.
  Existing operations may finish. Check no remaining sessions, KVM processes
  or writers. Do not remove lock files to force progress. Verify source volume
  identity and last known generation. Keep backup storage independent, encrypted,
  access controlled and tested for restoration. Do not copy a live state tree.

```bash
# Backup: state is the stopped account's existing state, backup is a NEW path.
receipt=$(python3 -IBS "$release/checkpoint.py" inspect "$state" "$account")
python3 -IBS "$release/checkpoint.py" copy "$state" "$account" "$receipt" "$backup"
test "$(python3 -IBS "$release/checkpoint.py" inspect "$backup" "$account")" = "$receipt"
```

Record `generation:SHA256` with account, time, volume, release and backup ID in
an independently protected recovery ledger. A checksum on the same disk cannot
detect rollback. A valid backup is not evidence that no newer writes exist.
Reconcile the approved recovery point and any data loss before restoring.

```bash
# Restore: use the independently retained expected receipt, NOT one read from the backup.
python3 -IBS "$release/checkpoint.py" copy "$backup" "$account" "${expected:?}" "$prep/state"
test "$(python3 -IBS "$release/checkpoint.py" inspect "$prep/state" "$account")" = "$expected"
```

Both copy destinations must be absent, with private 0700 parents owned by the
service UID. Only the checkpoint is transferred. Device and join files start
empty. For genesis or restore, the trusted operator must install `prep/state`
as the **absent** `state` on that same filesystem using no-replace rename, sync
the directories and verify `volume.py verify` as the service user. Preserve
0700 on `state`, 0600 on its files and root ownership on the mount root. Verify
the retained receipt again after restore. Never promote `publishing`, `txn-*`
or `form.pending`. Fence the old host and follow the broker's full cold wait
and pin replacement rules. On uncertainty, stay drained and preserve both copies.
