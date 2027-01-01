"""Ahead-of-time target for the published Form Systems work graph.

The work graph supplies procedures, rows, edges, calls and selected recipes.
The linked model supplies each recipe's resolved operands, including layout
and symbol relocations. Neither file nor any site/opcode table goes to the GPU.
"""

import re
from dataclasses import dataclass
from graphlib import TopologicalSorter
from pathlib import Path

import image
from image import require

HERE = Path(__file__).resolve().parent
# The machine part of each image is pinned by image.linked. The target
# implements the two architecture profiles' trusted calls, not their x86 ABI.
KERNEL = {
    "kEnter": 1, "kCopy": 3, "kFill": 3, "putByte": 1, "burstBytes": 1,
    "debugBytes": 3, "kHalt": 1, "kIdle": 0, "kSetGS": 1, "kGetGS": 0,
    "kSetFS": 1, "kGetFS": 0, "kClock": 0, "readFault": 0, "kRoot": 0,
    "kInvalidate": 1, "kPrefix": 3, "kSetWords": 3, "kSwitch": 1,
    "kSaveFP": 1, "kLoadFP": 1, "getEntropy": 2, "wallRead": 1,
    "kbdStatus": 0, "kbdData": 0,
}
USER = {"fpRawRead": 2, "fpRawWrite": 2, "fpOnStack": 3}
# Resolved argument slots/literals in Form's SystemRecipe vocabulary.
ARGS = ("ST", "VW", "YZ", "bc", "ef", "hi")
TEST = dict(zip("IJKLMN", ("==", "!=", "<", ">", "<=", ">="), strict=True))
BINARY = {"A": "+", "0": "-", "B": "&", "w": "|", "3": "^", "G": "*"}
COUNTERS = {
    "kernelStart": "boots", "kernelTrap": "traps", "fpSchedule": "schedule",
    "fpTurn": "turns", "fpDispatch": "dispatches",
}


@dataclass(frozen=True)
class Row:
    site: int
    ops: str
    args: tuple[int, ...]
    call: str | None
    branch: int | None


@dataclass
class Procedure:
    name: str
    frame: int
    rows: list[Row]
    user: bool

    @property
    def arity(self):
        return len(self.rows[0].ops) - 3


def procedures(data, base):
    """Join and cross-check every published row, including zero-cost labels."""
    user = base == image.USER
    raw = USER if user else KERNEL
    work = data["form-fip.work" if user else "form-kernel.work"].decode("ascii").splitlines()
    sites = image.linked(data, base)
    prefix = next(i for i, s in enumerate(sites) if s.proc != "@raw")
    starts = {s.proc: i for i, s in enumerate(sites) if s.op == "x"}
    # Assembly alignment NOPs share the ordinal of the following raw row.
    raw_sites = {s.row: i for i, s in enumerate(sites[:prefix])}
    effects = work[3].split("effects=")[1]
    require(list(raw_sites) == list(range(len(effects))) and
            "".join(sites[i].effect for i in raw_sites.values()) == effects,
            "unexpected raw machine effects")
    covered = prefix
    entries, result = {}, {}
    for line in work[4:]:
        kind, name, *tail = line.split()
        fields = dict(item.split("=", 1) for item in tail)
        if kind in ("raw", "work"):
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) and name not in entries,
                    "duplicate or invalid Form procedure")
            if kind == "raw":
                pos = int(fields["pc"])
                require(name in raw and pos in raw_sites, "unknown native machine entry")
                entries[name] = raw_sites[pos]
                continue
            require(name in starts and name not in raw, "missing or shadowed procedure")
            at = starts[name]  # Work and link order need not match.
            frame = int(fields["local_frame_bytes"])
            require(0 < frame <= 4096 and frame % 16 == 0, "unexpected frame")
            proc = result[name] = Procedure(name, frame, [], user)
            entries[name] = at
            continue
        require(kind == "row" and result and int(name) == len(proc.rows), "bad row index")
        ops = fields["ops"]
        ops = "" if ops == "-" else ops
        group = sites[at : at + len(ops)]
        require(
            len(ops) == int(fields["instructions"]) <= 9
            and ops == "".join(s.op for s in group)
            and fields["effects"] == ("".join(s.effect for s in group) or "-")
            and all(s.proc == proc.name and s.row == int(name) and s.frame == proc.frame
                    and 0 <= s.arg < 2**64 for s in group),
            f"work/model disagreement in {proc.name} row {name}",
        )
        branch = int(fields["branch"]) if "branch" in fields else None
        require(
            (branch is not None) == (ops[-1:] in set("HIJKLMN"))
            and ("call" in fields) == ("C" in ops)
            and fields.get("next") == (None if ops.endswith(("H", "y")) else str(int(name) + 1)),
            "inconsistent control flow",
        )
        proc.rows.append(Row(at, ops, tuple(s.arg for s in group), fields.get("call"), branch))
        at += len(ops)
        covered += len(ops)
    require(covered == len(sites) and entries.keys() == result.keys() | raw.keys(), "incomplete image")
    for p in result.values():
        first = p.rows[0]
        require(
            0 <= p.arity <= 6 and first.ops == "xQz" + "UXadgj"[:p.arity]
            and first.args == (0, 0, p.frame, *range(8, 8 * p.arity + 1, 8))
            and p.rows[-1].ops.endswith(("H", "y")),
            f"invalid procedure boundary: {p.name}",
        )
        for r in p.rows:
            if r.branch is not None:
                require(0 < r.branch < len(p.rows) and p.rows[r.branch].site == r.args[-1],
                        "branch outside procedure or wrong destination")
            if r.call:
                require(entries.get(r.call) == r.args[r.ops.index("C")], "call target mismatch")
                n = raw[r.call] if r.call in raw else result[r.call].arity
                require(r.ops[n:] in ("C", "Cm") and all(r.ops[i] in ARGS[i] for i in range(n)),
                        "wrong call arguments")
    return result


def clones(p):
    # OpenCL C forbids even syntactic recursion. Statically unroll loader
    # and page-tree depth. A nested epoll leaf cannot itself be an epoll.
    # Violating any of these preconditions aborts the entire device request.
    count = {"elfObject": 2, "spWalk": 4, "fdReady": 2}.get(p.name, 1)
    for level in range(count):
        name = p.name if not level else f"{p.name}_{level}"
        edges = {r.call: r.call for r in p.rows if r.call}
        if p.name in ("elfObject", "spWalk"):
            edges[p.name] = f"{p.name}_{level + 1}" if level + 1 < count else None
        if p.name == "evWatch":
            edges["fdReady"] = "fdReady_1"
        if p.name == "fdReady" and level:
            edges["eventReady"] = None
        yield name, edges


def statement(p, r, edges):
    ops, a = r.ops, r.args

    def slot(i):
        require(0 < a[i] <= p.frame and a[i] % 8 == 0, "bad Form local")
        return f"v{a[i] // 8}"

    def operand(i, kinds):
        require(ops[i] in kinds, "unexpected operand recipe")
        return slot(i) if ops[i] == kinds[0] else f"{a[i]}UL"

    if not ops:
        return ""
    if ops == "H":
        return f"goto L{r.branch};"
    if r.call:
        if edges[r.call] is None:
            return "return fault(d, BAD_DEPTH);"
        args = "".join(", " + operand(i, ARGS[i]) for i in range(ops.index("C")))
        assign = slot(-1) + " = " if ops.endswith("m") else ""
        return f"{assign}F_{edges[r.call]}(d{args}); CHECK();"
    if ops == "Pm":
        return f"{slot(1)} = {a[0]}UL;"
    x = operand(0, "kl")
    if ops[1:] == "Oy":
        return f"return {x};"
    if ops[1:] == "m":
        return f"{slot(1)} = {x};"
    space = "u" if p.user else "k"
    if len(ops) == 3 and ops[1] in "nopq" and ops[2] == "m":
        width = 1 << "nopq".index(ops[1])
        return f"{slot(2)} = {space}load(d, {x} + {a[1]}UL, {width}); CHECK();"
    y = operand(1, "bc")
    if len(ops) == 3 and ops[2] in "rstu":
        width = 1 << "rstu".index(ops[2])
        return f"{space}store(d, {x} + {a[2]}UL, {width}, {y}); CHECK();"
    if r.branch is not None:
        require(len(ops) == 4 and ops[2] == "D" and ops[3] in TEST, "invalid comparison")
        return f"if ({x} {TEST[ops[3]]} {y}) goto L{r.branch};"
    require(ops.endswith("m"), "missing result")
    key = ops[2:-1]
    if key in BINARY:
        expr = f"{x} {BINARY[key]} {y}"
    elif key in ("1", "2"):
        expr = f"{x} {'<<' if key == '1' else '>>'} ({y} & 63UL)"
    elif key == "40E":
        expr = f"{x} >= {y} ? {x} - {y} : 0UL"
    elif key in ("4F", "4FR"):
        op = "/" if key == "4F" else "%"
        return f"if (!{y}) return fault(d, BAD_DIV); {slot(-1)} = {x} {op} {y};"
    else:
        raise ValueError(f"unsupported Form work row {ops}")
    return f"{slot(-1)} = {expr};"


def signature(p, name):
    args = "".join(f", ulong v{i+1}" for i in range(p.arity))
    return f"static NOINLINE ulong F_{name}(Device *d{args})"


def emit(program):
    funcs = {name: (p, edges) for p in program.values() for name, edges in clones(p)}
    # Check the actual post-specialization call graph, not a trace of test runs.
    graph = {name: sorted({t for t in edges.values() if t}) for name, (_, edges) in funcs.items()}
    graph.update({"fpOnStack": {"fpDispatch"}, "fpRawRead": {"kernelTrap"},
                  "fpRawWrite": {"kernelTrap"}})
    order = tuple(TopologicalSorter(graph).static_order())
    require(set(order) <= funcs.keys() | KERNEL.keys() | USER.keys(), "unlinked native call")
    lines = []
    for name in order:
        if name not in funcs:
            continue
        p, edges = funcs[name]
        lines.append(signature(p, name) + " {")
        if p.frame // 8 > p.arity:
            lines.append("ulong " + ", ".join(f"v{i}" for i in range(p.arity+1, p.frame//8+1)) + ";")
        lines.append("TICK();")
        if p.name in COUNTERS:
            lines.append(f"++d->vm.{COUNTERS[p.name]};")
        labels = {r.branch for r in p.rows if r.branch is not None}
        loops = {r.branch for i, r in enumerate(p.rows) if r.branch is not None and r.branch <= i}
        for i, r in enumerate(p.rows[1:], 1):
            if i in labels:
                lines.append(f"L{i}:" + (" TICK();" if i in loops else ""))
            code = statement(p, r, edges)
            if code:
                lines.append(code)
        lines.append("}")
    return "\n".join(lines) + "\n"


def build(data, dest, handoff):
    supervisor = procedures(data, image.KERNEL)
    user = procedures(data, image.USER)
    require(not supervisor.keys() & user.keys(), "ambiguous native symbol")
    program = supervisor | user
    require(COUNTERS.keys() <= program.keys(), "missing scheduler entry")
    elf = data["form-kernel.elf"]
    boot, rw = image.load_kernel(elf)
    ro = image.segments(elf, image.KERNEL)[2][1]
    text = image.segments(data["form-fip"], image.USER)[1][2]

    def addresses(name):
        return [r.args[0] for r in program[name].rows if r.ops == "Pm"]

    # Entry.form reserves GDT, TSS and IDT before the bootstrap page tables.
    root = rw + 8192
    require(root in addresses("taskHandoff") and addresses("kRights")[:2] == [ro, rw],
            "unexpected supervisor address profile")
    stacks, = addresses("fpStack")
    require(stacks % 4096 == 0 and stacks >= image.USER + len(text), "unexpected FIP stacks")
    limits = dict(MEM_BYTES=image.RAM, MBI=image.MBI, U_START=image.USER, U_BYTES=len(text),
                  RO_START=ro, RW_START=rw, BOOT_ROOT=root, FP_STACKS=stacks)
    header = "".join(f"#define {k} {v}u\n" for k,v in limits.items())
    source = "\n".join((header, handoff, (HERE / "memory.cl").read_text(),
                        (HERE / "native.cl").read_text(), emit(program),
                        (HERE / "start.cl").read_text(), (HERE / "handoff.cl").read_text()))
    (dest / "ram").write_bytes(boot)
    (dest / "init").write_bytes(data["form-fip"])
    (dest / "native.cl").write_text(source)
    return len(supervisor), len(user), sum(len(p.rows) for p in program.values())
