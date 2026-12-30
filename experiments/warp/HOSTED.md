# Form Warp: choosing a rented GPU

**Use Modal Functions for the comparison.** First choice for a single general-purpose run: one 96 GB RTX PRO 6000 Blackwell. The L4 is the low-cost control and the H200 is the bandwidth control. Include the CPU worker or we learn nothing about comparative cost. These are candidates, not a measured cloud ranking. This checkout does not provision EC2, change quotas, deploy an app, or launch any Modal compute by default.

## Price and availability check, 2026-12-30 UTC

USD per hour. The quote uses the active workspace's **Function** rates, not sandbox rates or the rounded public price. Each GPU has 2 physical host cores and 6 GiB of host memory. The CPU control has 16 physical cores and 8 GiB. The workspace reported $0.04730/core-hour and $0.00800/GiB-hour. Requote on any other account. Memory bandwidth is the vendor specification, not observed application bandwidth.

| Worker | GPU only | Including host | 180 s | GPU memory | GB/s | Throughput needed vs CPU for equal cost |
|:--|--:|--:|--:|--:|--:|--:|
| 16-core CPU | n/a | 0.8208 | 0.0410 | n/a | n/a | 1.000× |
| L4 | 0.8000 | 0.9426 | 0.0471 | 24 GB | 300 | 1.148× |
| RTX PRO 6000 | 3.0300 | 3.1726 | 0.1586 | 96 GB | 1,597 | 3.865× |
| H200 | 4.5400 | 4.6826 | 0.2341 | 141 GB | 4,800 | 5.705× |

The RTX has slightly more GPU memory per dollar than the H200. But the H200 needs only **1.476×** the RTX's useful throughput to break even and has about 3× its peak bandwidth. The RTX needs **3.366×** L4 throughput. Do not pick a winner from tensor FLOPS: these kernels use integer arithmetic, byte permutations, indexed loads and atomics. This CPU comparison buys compute, not equal memory capacity. For a capacity-bound workload reprice the CPU's actual RAM requirement, include runtime and scratch space, and do not count shared host RAM twice.

AWS Price List `AmazonEC2`, publication 2026-12-29, `us-east-1`, On-Demand Linux, shared tenancy, used capacity, no preinstalled software: `g6.xlarge` L4 $0.80480/h, `g6e.xlarge` L40S $1.86100/h, `g7e.2xlarge` RTX PRO 6000 $3.36312/h, `p5.4xlarge` H100 $6.88000/h, `c8a.16xlarge` $3.44864/h and `c8g.16xlarge` $2.55232/h. EC2 prices already include the instance's CPUs and RAM. They exclude any separate storage, public IPv4, traffic or taxes. EC2 listed these instance types in the region. At preflight **both G/VT and P On-Demand quotas were zero** in the selected account and region. Listed does not mean launchable. No quota request was made.

Sources: [Modal public rates](https://modal.com/pricing), `modal billing rates --json` for workspace rates, [GPU choices](https://modal.com/docs/guide/gpu), [CUDA](https://modal.com/docs/guide/cuda), [resource requests and limits](https://modal.com/docs/guide/resources), [timeouts](https://modal.com/docs/guide/timeouts), [EC2 Price List](https://pricing.us-east-1.amazonaws.com/offers/v1.0/aws/AmazonEC2/current/us-east-1/index.csv), `aws ec2 describe-instance-type-offerings` and `aws service-quotas get-service-quota` for `L-DB2E81BA` and `L-417A185B`. Specifications: [L4](https://www.nvidia.com/en-us/data-center/l4/), [RTX](https://www.nvidia.com/en-us/data-center/rtx-pro-6000-blackwell-server-edition/), [H200](https://www.nvidia.com/en-us/data-center/h200/).

## Reproduce without renting anything

Run from this directory with `uv` and a trusted checkout. An existing authenticated Modal profile is needed for the read-only quote, not the tests or offline CUDA compilation.

```sh
uv run --python 3.12 cloud.py
uv run --python 3.12 test_costs.py
uv run --python 3.12 --with cuda-bindings==13.5.1 --with nvidia-cuda-nvrtc-cu12==12.9.86 bench.py --backend cubin
```

The last command builds the checked inputs and uses NVIDIA NVRTC to generate actual sm_89, sm_90 and sm_120 binaries locally. Compilation is not execution. CUDA kernels are ordinary bounded launches, not the driver's persistence mode. They do not assume a grid-wide barrier, concurrent residency of every block, device-side launches or a CPU-mapped doorbell. On a real GPU the driver path records device name, memory, SM, driver, number of multiprocessors and the kernel execution timeout attribute. A Function has its own timeout, independent of the GPU watchdog. No permanent kernel, uninterrupted allocation, live inventory or cold start is promised by the API.

The resident follow-up (`1104da316`) also compiled offline for all three architectures. It includes `thaw_run` and `mailbox_grid` alongside the ticket kernels. `mailbox_grid` uses 5,120 bytes of shared memory per block and one barrier. The 1% CPU controls include smaller warmed OpenMP teams. A `t1_` result still pays for the **whole** allocated CPU worker. No assumed discount or unmeasured parallel replication of small requests enters the cost calculation.

## Only after authorizing paid work

```sh
uv run --python 3.12 cloud.py --run --max-estimate-usd 1 > rented.jsonl
python3 economics.py rented.jsonl
```

The default four **sequential**, attached, single-use jobs total **$0.48093** if each spends 180 seconds executing. Including 60 seconds of startup and 2 seconds idle per worker at those same rates gives **$0.646584**. This is an estimate guard, **not a provider-enforced invoice cap**. Image builds, infrastructure restarts, egress, billing lag and tax can change the charge. The script caps requested CPU/RAM, uses a single container per job, sets zero application retries, rechecks pricing after the local proof build and stops if pricing changed. No deployment, persistent volume, automatic hardware fallback, in-container network or workspace secrets. The only inputs beyond the allowlisted pilot files and serialized function are checked grant/debit lowering, the 7,168-byte transition table, a 2,874-byte Form source fixture at this revision and identity hashes. `--targets CPU RTX-PRO-6000` narrows the plan. Run the **same** sizes and rounds for comparisons.

Each line records the actual device, raw times, worker elapsed time, client elapsed time (including scheduling and build) and quoted plan. `economics.py` reports individual contract winners by total measured wall time, not by device timer or the fastest trial. For a fixed method, `$/billion = hourly_USD × sum(wall_ns) / (3600 × trials × useful_completions_per_trial)`. For `restore_one` the unit is one restoration, not a completed application. Numbers are conditional on sustained resident work, not the cost of an idle fleet. To reconcile actual charges, use the provider's completed billing report, not the warm service estimate. Do not attach a cloud price to an Arc measurement.
