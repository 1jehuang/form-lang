"""Bounded Arc lab worker. One compute dispatch per predeclared case, no oracle."""

import json
import sys
from hashlib import sha256
from pathlib import Path

if (
    Path(__file__) != Path("/render.py")
    or not sys.flags.isolated
    or "NoNewPrivs:\t1\n" not in Path("/proc/self/status").read_text()
    or any(Path(p).exists() for p in ("/home", "/form", "/dev/kvm", "/dev/dri/card0"))
    or any(
        not s.lstrip().startswith("lo:")
        for s in Path("/proc/self/net/dev").read_text().splitlines()[2:]
    )
):
    sys.exit("run the isolated Arc fixture launcher")

sys.path.append("/packages")
import numpy as np
import pyopencl as cl


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def device():
    gpu = next(
        d
        for p in cl.get_platforms()
        for d in p.get_devices(cl.device_type.GPU)
        if d.vendor_id == 0x8086 and d.available and d.endian_little and "B390" in d.name
    )
    features = {v.name for v in gpu.opencl_c_features}
    require(
        {
            "__opencl_c_subgroups",
            "__opencl_c_work_group_collective_functions",
            "__opencl_c_atomic_order_acq_rel",
            "__opencl_c_atomic_scope_device",
        }
        <= features,
        "missing OpenCL C 3.0 features",
    )
    require(
        {"cl_khr_subgroup_shuffle", "cl_khr_throttle_hints"} <= set(gpu.extensions.split()),
        "missing shuffle or throttled waits",
    )
    caps = (1 << 1) | (1 << 5)  # CL_DEVICE_ATOMIC_ORDER_ACQ_REL, SCOPE_DEVICE
    require(
        gpu.atomic_memory_capabilities & gpu.atomic_fence_capabilities & caps == caps,
        "device atomics unavailable",
    )
    context = cl.Context([gpu])
    queue = cl.CommandQueue(
        context,
        properties=[
            cl.queue_properties.PROPERTIES,
            cl.command_queue_properties.PROFILING_ENABLE,
            0x1097,
            1 << 2,
        ],
    )
    require(
        not queue.properties & cl.command_queue_properties.OUT_OF_ORDER_EXEC_MODE_ENABLE,
        "expected an in-order queue",
    )
    return gpu, queue


def run(gpu, q, name, width, groups, digest):
    require(name.isalnum() and width in (1, 2, 64, 256) and 1 <= groups <= 5, "bad lab case")
    code = Path("/fixtures", name + ".cl").read_bytes()
    require(len(code) <= 4096 and sha256(code).hexdigest() == digest, "unexpected shader")
    program = cl.Program(q.context, code.decode("ascii")).build(
        options=["-cl-std=CL3.0", "-Werror"]
    )
    require(program.kernel_names == "form_gpu", "unexpected program")
    kernel = cl.Kernel(program, "form_gpu")
    info = cl.kernel_work_group_info
    local = kernel.get_work_group_info(info.LOCAL_MEM_SIZE, gpu)
    require(kernel.num_args == 3 and local <= gpu.local_mem_size, "invalid kernel ABI")
    require(
        tuple(kernel.get_work_group_info(info.COMPILE_WORK_GROUP_SIZE, gpu)) == (width, 1, 1)
        and width <= kernel.get_work_group_info(info.WORK_GROUP_SIZE, gpu)
        and width <= gpu.max_work_item_sizes[0],
        "workgroup shape rejected",
    )
    size = width * groups
    data = np.fromfile("/fixtures/input.bin", dtype="<u4", count=size)
    require(len(data) == size, "short input")
    output = np.full(size + 16, 0xA5A5A5A5, dtype="<u4")
    cell = np.array([11] + [0xABABABAB] * 16, dtype="<u4")
    mf = cl.mem_flags
    src = cl.Buffer(q.context, mf.READ_ONLY | mf.COPY_HOST_PTR, hostbuf=data)
    dst = cl.Buffer(q.context, mf.WRITE_ONLY | mf.COPY_HOST_PTR, hostbuf=output)
    word = cl.Buffer(q.context, mf.READ_WRITE | mf.COPY_HOST_PTR, hostbuf=cell)
    event = kernel(q, (size,), (width,), src, dst, word)
    cl.enqueue_copy(q, output, dst, is_blocking=True)
    cl.enqueue_copy(q, cell, word, is_blocking=True)
    return {
        "source": digest,
        "local_bytes": local,
        "event_ns": event.profile.end - event.profile.start,
        "output": output.tolist(),
        "cell": cell.tolist(),
    }


gpu, queue = device()
cases = json.loads(Path("/fixtures/jobs.json").read_text())
require(len(cases) == 6, "wrong fixture count")
print(
    json.dumps(
        {
            "gpu": gpu.name,
            "driver": gpu.driver_version,
            "cases": {key: run(gpu, queue, key, *args) for key, args in cases.items()},
        }
    )
)
