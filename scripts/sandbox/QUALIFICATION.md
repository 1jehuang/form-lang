# Offline Form sandbox qualification, 2026-12-29 to 2026-12-30 UTC

**Local pass, not production approval.** One Linux x86-64 development laptop,
kernel `7.3.6-arch1-2`, Python 3.14.10, OpenSSH 10.6p2, bubblewrap 0.13.1,
systemd 262.2. Synthetic accounts only. Follow the [runbook](README.md) to
reproduce. These are observations, not trusted pins to adopt automatically.

## Tested identities

| Subject | Revision or SHA-256 |
| --- | --- |
| Native Form kernel archive | `9c62213ccff60034b698cc311a2f5b45455f2b22` |
| Kernel input inventory | `c1da0b683733a202db2f9800e25f6a11844871645449e249d79860c852296907` |
| `form-os check` image | `eeb0c69f04be447c333c757168815d9493a21fd115596bedb0f25f76fa187849` |
| Host publication and acceptance code | `ea952e271`, `17dcd53b1` |
| Release `SHA256SUMS` digest | `f50271c55be1713e2e3edc573e97872f21d40796fef0abf7aeb85b064f31823e` |
| Guest Jcode payload, not the gateway | `c0aa9524978bc40c74b01b3899c710aa960719ded759ec938040cbad24b059d3` |
| Jcode gateway source for final check | `b00a9533053adbe2868b530290d636d3e6db6f62` |
| Rust `jcode-app-core` test executable | `e13ad80b1329acd3a01973e9822b0e2574d04310706d59ac279b72e0e8593143` |
| Backend profile, templates and operations guide | `67e0fa7`, `cf59002` |

## Observed results

* Native build and linked proof checks completed. The matching checkout and
  portable image reported the same image and input digests. The launcher
  contract, real host NoopProvider Registry and two raw one-vCPU workers passed.
  The raw worker could still write after cancellation. It is **not** the hosted
  persistence boundary.
* Two assemblies from **one** fresh native build produced byte-identical
  manifests. All 24 listed files verified. A synthetic host overlay retained
  the drain sentinel. The packaged controller table matched the checked Form
  source. All 80 one-cell variations and four malformed quotations were rejected.
* 10 controller/storage and 5 package cases passed, including simulated sync
  failures around rename, stale receipts and a competing output directory.
  The pinned stream adapter passed its descriptor, EOF and failure checks.
  `systemd-analyze verify`, `sshd -t`, effective policy checks and real forced
  SSH handshakes passed. Authentication used disposable fixture keys, not EIC.
* Two account guests held independent KVM VM and vCPU descriptors concurrently.
  All six tools and hooks passed. Cancellation **after guest sync** and a lost
  SSH writer both preserved the prior committed contents. Second-key exclusion,
  warm drain, stopped backup, restore into a new state and new-device readback
  passed. Backup and restore used local directories, not independent EBS media.
* On the final gateway snapshot, 24 sandbox regressions passed. The default
  suite ignored four fixture tests. The Form one was separately run and passed
  with actual SSH/KVM, four rejected host pins, four admitted probes and four
  committed calls across mobile and mixed-device scenarios. The other three
  (Docker and continuity) were not run as part of this gate.
* Backend: 25 execution tests including the Fargate path passed with local SQLite
  and AWS mocks. Three policy tests, cached `cfn-lint` 1.63.0 for `us-east-1`
  and deployment inventory passed. The documented registration, enable, disable
  and replacement statements were also exercised on an in-memory database.

## Eight-channel load

Each run used a fresh cgroup with 200% CPU, 2560 MiB memory high, 3 GiB maximum,
zero swap and 256 tasks. The final run added NoNewPrivileges, disabled core dumps,
an explicit overlapping-VM check and a partial final batch. The workload was
small synthetic appends queued behind one writer, **not** eight concurrent
writers on a disk. A cold audit found each append exactly once and the expected
generation. No OOM or task denial was reported in either run.

| Appends | Append phase | p50 | p95 | Aggregate memory peak | Peak tasks |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 139.03 s | 3.976 s | 4.743 s | 1064.7 MiB | 77 |
| 259 | 180.55 s | 5.085 s | 6.081 s | 1065.2 MiB | 77 |

Times include queueing and client read order. Other local workloads, including
compilation, ran concurrently. These are not a capacity or latency guarantee.

## Not established

No production access, deployment or customer workload. Require a separate,
approved nonproduction trial of actual EC2 bare metal and its running host OS,
privileged mount and systemd preflight, Nitro EBS/KMS and power-loss durability,
IAM/EIC, network isolation, provider responses, real D1 and gateway routing.
Verify observability, sustained representative traffic, costs, independent
backups, old-host fencing and disaster recovery against agreed objectives.
Require release review and rollout approval before any production push. Internal
production dogfood is a later gate, not part of this result.
