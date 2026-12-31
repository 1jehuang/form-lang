"""A suspend point in the published Form scheduler, not a second scheduler."""

import re
import shutil
import subprocess as sp
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import image
import native
import pilot
from image import require

# Fixed single-task admission profile. The linked interpreter's 17-chunk
# relay profile identified these complete supervisor procedures. Neither a
# call order nor an observed branch enters this file. Keep all FIP procedures.
# Any edge to another supervisor procedure is a hard device error.
PROFILE = """
FaultCode FillRead FillWrite Gate PageAllowed PayloadChannel ViewRights acBind acOwner acRam
aioDrop apiBoot apiGuard apiZone archiveFormat archiveLookup archivePathOk archiveSlot bootCommand
bootHidden buildStack bvFind bvName cgSeed clockExit cpuCount devIO devVolume elfObject emitBytes
eventForget execPath fdAssign fdCall fdDrop fdEntry fdIO fdInit fdInitSlots fdInstall fdSlot
fdSweep fdTransfer fifoAbort fifoWaitSlot flockDrop fsInit fsName fsNode fsProgram imageArgv
imageBoot imageEnv imageFile imageInit imageInput imageInputSize imageOwner imagePath imageSize
imageUid kAlloc kBegin kExit kFinish kFlush kHex kMemory kPuts kRights kStrEq kTicks kVacant kZero
kernelStart kernelTrap linuxCall loadExec memInit nsAdd nsDir nsInside nsLen nsOrigin nsReserved
nsSave nsSlot nsStoreSlot optInsert parentNotify pgBus pgBytes pgDecode pgEdit pgEntry pgFault
pgFileEntry pgFill pgFind pgFresh pgGive pgLimit pgPair pgParse pgPermitted pgRamCheck pgRetire
pgTake pgTakeDepth pgTakeUser pgViewEntry pgWalk procBoot procCapture procMountBoot ptyDetach
ptyNodes ramInit rdBoot rdParents recordClose rightsTable rightsWindow robustExit scratchDirect
scratchInit scratchTotal scriptBinding scriptExec selectTransport setupTransport sigInit
signalChild spBuild spFrame spJudge spLeaf spPut spWalk spaceDrop spaceNew stackVector taskAlone
taskAt taskClear taskComplete taskFrame taskInit taskName taskReleaseVfork taskRetire taskSelf
trapMode twinJoin twinStart userOk vdSource vmDemand vmUsed vmView volumeMount volumeSync vrChosen
vrSelect wallEpoch wallInit wallNumber wallSample watchEvent
"""
SUPERVISOR = frozenset(PROFILE.split())
CLONES = {"elfObject_1", "spWalk_1", "spWalk_2", "spWalk_3"}

# This exact generated loop is the only candidate for ClearBlock.form. The
# first TICK has already executed. Seven more must fit without a fault.
CLEAR_LOOP = """L1: TICK();
if (v2 < 8UL) goto L7;
ustore(d, v1 + 0UL, 8, 0UL); CHECK();
v1 = v1 + 8UL;
v2 = v2 >= 8UL ? v2 - 8UL : 0UL;
goto L1;"""


def proof(work):
    """Check both actual FIP cuts and reject their semantic mutants."""
    work.mkdir()
    for name in (
        "FpWord",
        "FpRunFlow",
        "FpSweep",
        "FpRound",
        "FpStreamFlow",
        "FpStreamLaw",
    ):
        shutil.copyfile(
            image.ROOT / "scripts/kernel/fip" / (name + ".form"),
            work / (name + ".form"),
        )
    changes = {
        "ResumeSweep": ("(load (save failed)))", "(load (save (lit 0x0))))"),
        "ClearBlock": ("write p z z (k", "write p z eight (k"),
    }
    for name, (old, new) in changes.items():
        src = (HERE / f"{name}.form").read_text()
        (work / f"{name}.form").write_text(src)
        (work / f"Bad{name}.form").write_text(src.replace(old, new, 1))
    checker = pilot.launch.JAIL + [
        "--ro-bind",
        image.ROOT / "form",
        "/form",
        "--ro-bind",
        work,
        "/work",
        "--chdir",
        "/work",
        "--remount-ro",
        "/",
        "--",
        "/form",
        "--check",
    ]
    for name in ("FpRound", "FpStreamLaw", *changes, *("Bad" + key for key in changes)):
        p = sp.run(
            checker + ["/work/" + name + ".form"],
            check=False,
            capture_output=True,
            timeout=15,
        )
        if name.startswith("Bad"):
            require(
                p.returncode == 1
                and f"{name[3:]}Checked failed type checking".encode() in p.stderr,
                f"missing refusal of {name}",
            )
        else:
            require(p.returncode == 0, f"Form rejected {name}: {p.stderr[:180]!r}")


def cut(user):
    # Model addresses are release-specific. Validate the operands instead of
    # freezing those addresses. `procedures` already resolved and checked all
    # branch/call targets against the linked machine bytes and work graph.
    p = user["fpSchedule"]
    rows = p.rows
    require(
        p.arity == 0 and p.frame == 48 and len(rows) == 18, "unexpected FIP scheduler"
    )
    require(
        [(i, r.branch) for i, r in enumerate(rows) if r.branch is not None]
        == [(8, 12), (10, 12), (14, 5), (15, 2)],
        "changed FIP sweep edges",
    )
    require(
        [(i, r.call) for i, r in enumerate(rows) if r.call]
        == [(6, "fpAt"), (7, "fpSlice"), (16, "fpSettle")],
        "changed FIP sweep calls",
    )
    # Only v5 = failed survives L2. The other four locals are overwritten
    # before use. L2 and L5 are different cuts, even though both are loops.
    require(
        [(r.ops, r.args) for r in rows[1:6]]
        == [("lm", (0, 40)), ("", ()), ("lm", (1, 8)), ("lm", (0, 32)), ("", ())]
        and rows[6].args[::2] == (8, 16)
        and rows[7].args[::2] == (16, 24)
        and rows[6].ops == rows[7].ops == rows[16].ops == "SCm"
        and [
            (r.ops, r.args[:-1] if r.branch is not None else r.args) for r in rows[8:16]
        ]
        == [
            ("kcDI", (24, 0, 0)),
            ("lm", (1, 32)),
            ("kcDJ", (24, 2, 0)),
            ("lm", (1, 40)),
            ("", ()),
            ("kcAm", (8, 1, 0, 8)),
            ("kcDM", (8, 8, 0)),
            ("kcDJ", (32, 0, 0)),
        ]
        and rows[16].args[::2] == (40, 40)
        and (rows[17].ops, rows[17].args) == ("kOy", (40, 0, 0)),
        "changed sweep locals",
    )
    # Suspending unwinds only direct returns of the result (no saved caller
    # computations). Never generalize this to arbitrary Form call stacks.
    tails = {
        ("fpMain", "fpPipeline"),
        ("fpPipeline", "fpSchedule"),
        ("fpMain", "fpCall"),
        ("fpCall", "fpSchedule"),
    }
    require(
        {
            (name, row.call)
            for name, body in user.items()
            for row in body.rows
            if row.call in {"fpSchedule", "fpPipeline", "fpCall", "fpMain"}
        }
        == tails,
        "unexpected scheduler caller",
    )
    for name, callee in tails:
        body = user[name].rows
        positions = [i for i, r in enumerate(body) if r.call == callee]
        require(
            len(positions) == 1 and positions[0] + 1 < len(body), "missing tail edge"
        )
        i = positions[0]
        require(
            body[i].ops.endswith("Cm")
            and body[i + 1].ops == "kOy"
            and body[i].args[-1] == body[i + 1].args[0],
            "non-tail scheduler continuation",
        )
    return p


def once(text, old, new):
    require(text.count(old) == 1, "changed native target boundary: " + old[:64])
    return text.replace(old, new)


def specialize(text, user):
    """Fail closed outside the profile. Bind both cuts to the emitted work."""
    cut(user)
    found = set()
    admitted = SUPERVISOR | CLONES | user.keys()

    def procedure(match):
        signature, name, body = match.groups()
        require(name not in found, "duplicate generated function")
        found.add(name)
        if name not in admitted:
            return signature + "\nreturn fault(d, BAD_TARGET);\n}"
        if name == "fpSchedule":
            body = once(
                body,
                "TICK();\n++d->vm.schedule;",
                "if (resuming(d)) { v5 = state(d)->failed; goto L2; }\n"
                "TICK();\n++d->vm.schedule;",
            )
            body = once(
                body, "L2: TICK();", "L2: if (suspend_sweep(d, v5)) return 0; TICK();"
            )
        if name == "fpClear":
            header, rest = CLEAR_LOOP.split("\n", 1)
            body = once(
                body,
                CLEAR_LOOP,
                header + "\n"
                "if (clear_block(d, v1, v2)) { v1 += 64; v2 -= 64; goto L1; }\n" + rest,
            )
        return signature + body + "\n}"

    result = re.sub(
        r"^(static NOINLINE ulong F_(\w+)\(Device \*d[^;\n]*\) \{)(.*?)^\}",
        procedure,
        text,
        flags=re.MULTILINE | re.DOTALL,
    )
    require(
        admitted <= found and len(found) == text.count("static NOINLINE ulong F_"),
        "incomplete native profile",
    )
    return result


def source(data, dest, header):
    # The common target validates every work recipe before specialization.
    counts = native.build(data, dest, pilot.handoff(dest.parent))
    raw = (dest / "native.cl").read_text()
    layer = (HERE.parent / "native.cl").read_text()
    entry = (HERE.parent / "start.cl").read_text()
    require(raw.count(layer) == raw.count(entry) == 1, "native substrate mismatch")
    prelude, graph = raw.split(layer)
    prelude = once(
        prelude,
        "uint dst = s->written, i = 0;",
        "uint dst = s->written, i = blocks(out + dst, ram + q, count, 1, 0);",
    )
    layer = once(
        layer,
        "if (!copy || p + n <= q || q + n <= p) {",
        "if (!copy || p + n <= q || q + n <= p) {\n"
        "    i = blocks(d->ram + p, d->ram + q, n, copy, (uchar)src);",
    )
    # Keep the original checks and full word debit, including on mismatches.
    charge = "d->bulk -= (uint)n * 8;"
    for name, fill in [("kPrefix", 0), ("kSetWords", 1)]:
        start = layer.index(f"static ulong F_{name}(")
        fn = layer[start : layer.index("\n}", start)]
        layer = once(
            layer,
            fn,
            once(
                fn,
                charge,
                charge
                + f"""
    if (!d->vm.user && p >= HIGH + RW_START && p - HIGH < MEM_BYTES &&
        8*n <= MEM_BYTES - (p - HIGH))
        return direct_words((global ulong *)(d->ram + (uint)p), (uint)n, x, {fill});""",
            ),
        )
    graph, gates = graph.split(entry)
    require(
        gates.strip() == (HERE.parent / "handoff.cl").read_text().strip(),
        "changed gates",
    )
    require(entry.count("kernel void boot(") == 1, "unexpected boot definition")
    init = entry.split("kernel void boot(")[0]
    user = native.procedures(data, image.USER)
    program = "\n".join(
        (
            (HERE / "blocks.cl").read_text(),
            prelude,
            header.read_text(),
            "#define F_fpRawRead raw_read",
            layer,
            "#undef F_fpRawRead",
            f"#define INIT_BYTES {len(data['form-fip'])}u",
            f"#define STREAM_START ({image.MODULE}u + 4096u + INIT_BYTES)",
            (HERE / "window.cl").read_text(),
            specialize(graph, user),
            init,
            (HERE / "serve.cl").read_text(),
            gates,
            (HERE.parent / "test_frames.cl").read_text(),
        )
    )
    (dest / "native.cl").write_text(program)
    return counts
