"""Propose a browser architecture for review, never for use during a build.

python3 -B browser/flow.py browser/A.form browser/B.form > proposed.form
Review the flows, cuts and assumptions independently before pinning. Form,
not this translator, checks the sources against the reviewed profile.
"""

import operator
import pathlib
import re
import sys
from collections import Counter
from dataclasses import dataclass

if __package__:
    from . import proof_sources
else:
    import proof_sources


BINARY = {"+": "plus", "-": "sat", "-%": "wrap", "*": "mul", "/": "quot",
          "%": "rem", "&": "band", "|": "bor", "^": "bxor", "<<": "shl", ">>": "shr"}
COMPARE = {"==", "!=", "<", ">", "<=", ">="}
BITS = {"&": operator.and_, "|": operator.or_, "^": operator.xor}
EFFECTS = "rwadm"


@dataclass
class Step:
    op: str
    args: tuple[str, ...] = ()  # Only value operands, never labels or symbols.
    dst: str = ""
    symbol: str = ""


def _step(words):
    dst = ""
    if words[1:2] == ["="]:
        dst, _, *words = words
    match words:
        case [value] if dst:
            return Step("copy", (value,), dst)
        case [a, op, b] if dst and op in BINARY:
            return Step(BINARY[op], (a, b), dst)
        case ["addr", name]:
            return Step("addr", (), dst, name)
        case ["call", name, *args]:
            return Step("call", tuple(args), dst, name)
        case [op, base, *offset] if op.startswith("load"):
            return Step("read" + op[4:], (base, *(offset or ["0"])), dst)
        case [op, base, value, *offset] if op.startswith("store"):
            return Step("write" + op[5:], (base, *(offset or ["0"]), value))
        case ["return", value]:
            return Step("ret", (value,))
        case ["if", a, op, b, "goto", label] if op in COMPARE:
            return Step(op, (a, b), symbol=label)
        case ["goto", label]:
            return Step("goto", symbol=label)
        case [label] if label.endswith(":"):
            return Step(":", symbol=label[:-1])
    raise ValueError(f"unsupported statement: {words}")


def _cuts(body, slots, labels):
    # Treat entry as a predecessor too, in case the first label starts a loop.
    edges = []
    incoming = Counter([0])
    back = set()
    for i, step in enumerate(body):
        succ = [] if step.op in ("goto", "ret") else [i + 1]
        if step.op == "goto" or step.op in COMPARE:
            target = labels[step.symbol]
            succ.append(target)
            if target <= i:
                back.add(target)
        edges.append(succ)
        incoming.update(succ)

    # Least fixed point: a destination kills the OLD binding only after reads.
    uses = [set(step.args).intersection(slots) for step in body]
    live = [set() for _ in body]
    changed = True
    while changed:
        changed = False
        for i in reversed(range(len(body))):
            after = set().union(*(live[j] for j in edges[i]))
            before = uses[i] | (after - {body[i].dst})
            if before != live[i]:
                live[i] = before
                changed = True
    cuts = {i: [s for s in slots if s in live[i]] for i in labels.values()
            if incoming[i] > 1 or i in back}
    return cuts, back


def _numbered(names, prefix):
    return {name: f"{prefix}{n}" for n, name in enumerate(dict.fromkeys(names), 1)}


def _mask(effects):
    return "".join(c if c in effects else "-" for c in EFFECTS)


def _number(word, constants):
    return constants[word] if word in constants else int(word, 0)


def _argument(term):
    return f"({term})" if " " in term else term


class Procedure:
    def __init__(self, name, params, lines, constants):
        self.name = name
        self.params = params
        self.constants = constants
        slots = params.copy()
        self.body = []
        for words in lines:
            if words == ["end"]:
                break
            if words[0] == "local":
                slots.extend(words[1:])
            else:
                self.body.append(_step(words))
        else:
            raise ValueError(f"missing end for {name}")

        self.calls = _numbered((s.symbol for s in self.body if s.op == "call"), "c")
        self.globals = _numbered((s.symbol for s in self.body if s.op == "addr"), "g")
        self.labels = {s.symbol: i for i, s in enumerate(self.body) if s.op == ":"}
        self.cuts, self.back = _cuts(self.body, slots, self.labels)
        self.direct = {s.op[0] for s in self.body if s.op.startswith(("read", "write", "addr"))}
        if any(s.op in ("quot", "rem") for s in self.body):
            self.direct.add("d")

    def term(self, i, env, jumps):
        """Symbolically run one path to a cut or return, forking at tests."""
        if i in jumps:
            return " ".join([jumps[i], *(env[s] for s in self.cuts[i])])
        step = self.body[i]
        op = step.op
        if op == ":":
            return self.term(i + 1, env, jumps)
        if op == "goto":
            return self.term(self.labels[step.symbol], env, jumps)
        args = [env[a] if a in env else f"(n {hex(_number(a, self.constants))})" for a in step.args]
        if op in COMPARE:
            yes, no = self.labels[step.symbol], i + 1
            if op in (">", "<="):
                args.reverse()
            if op in ("!=", "<=", ">="):
                yes, no = no, yes
            test = "eq" if op in ("==", "!=") else "lt"
            arms = [_argument(self.term(j, env, jumps)) for j in (yes, no)]
            return " ".join([test, *args, *arms])
        if op == "copy" or op == "addr":
            value = args[0] if op == "copy" else self.globals[step.symbol]
            return self.term(i + 1, env | {step.dst: value}, jumps)
        head = self.calls[step.symbol] if op == "call" else op
        expr = " ".join([head, *args])
        if op == "ret":
            return expr
        if op.startswith("write"):
            return f"{expr} {_argument(self.term(i + 1, env, jumps))}"

        var = f"v{i}"
        rest = self.term(i + 1, env | {step.dst: var}, jumps)
        cont = f"(fun({var}:V)=> {rest})"
        if op in ("call", "quot", "rem") or op.startswith("read"):
            if rest == f"ret {var}":
                return f"{expr} ret"
            return f"{expr} {cont}"
        # Inline pure operations unless sharing saves space. In particular, a
        # sequence of x = x + x must not expand into an exponential tree.
        inline = re.sub(rf"\b{var}\b", f"({expr})", rest)
        return min(inline, f"{cont} ({expr})", key=len)

    def segments(self, cuts):
        jumps = _numbered(cuts, "j")
        entry = self.term(0, _numbered(self.params, "x"), jumps)
        rows = [" ".join(["flow", self.name, *self.globals, ":", entry])]
        for i in cuts:
            live = self.cuts[i]
            term = self.term(i + 1, _numbered(live, "x"), jumps)
            rows.append(" ".join(["cut", self.name, self.body[i].symbol, *live, ":", term]))
        return "\n".join(rows)

    def render(self, total):
        masks = f"{_mask(self.direct)}/{_mask(total)}"
        header = " ".join(["proc", self.name, str(len(self.params)), masks, *self.calls])
        # A shared short return can cost less inline. Never unfold a backedge.
        cuts = list(self.cuts)
        best = self.segments(cuts)
        for i in reversed(self.cuts):
            if i not in self.back:
                fewer = [j for j in cuts if j != i]
                trial = self.segments(fewer)
                if len(trial) <= len(best):
                    cuts, best = fewer, trial
        return header + "\n" + best


def _layouts(text, constants):
    text = re.sub(r"#.*", "", text)
    pattern = r"^layout (\w+)(?: at (\d+))? where\b(.*?)(?=^\S|\Z)"
    for name, origin, fields in re.findall(pattern, text, re.M | re.S):
        offset, alignment = int(origin or 0), 1
        for field, width in re.findall(r"(\w+)\s*:\s*(\d+)", fields):
            size = int(width)
            alignment = max(alignment, size)
            offset += -offset % size
            constants[f"{name}_{field}"] = offset
            offset += size
        constants[f"{name}_size"] = offset + (-offset % alignment)


def _module(path):
    digest, files = proof_sources.resolve(path.parent, path.stem)
    source = files.pop(path.stem).decode()
    direct = set(re.findall(r'(?m)^import (\w+)$', source))
    for name in files.keys() - direct:
        if re.search(rb'(?m)^(layout|bitlayout|word|mask|policy|dispatch|system)\s', files[name]):
            raise ValueError(f"{path}: nested executable or layout import {name}")
    constants = {}
    headers = [line[2:] for line in source.splitlines() if line.startswith("# law ")]
    # These are independent claims, never inferred from the body or call graph.
    claims = [line[2:] for line in source.splitlines() if line.startswith("# compose ")]
    links = {}
    for claim in claims:
        fields = claim.split()
        if len(fields) < 4 or fields[1] in links:
            raise ValueError(f"{path}: malformed or repeated composition: {claim}")
        links[fields[1]] = claim
    rows = (line.partition("#")[0].split() for line in source.splitlines())
    lines = (words for words in rows if words)
    for words in lines:
        if words[0] == "import" and len(words) == 2:
            stem = words[1]
            _layouts(files[stem].decode(), constants)
        elif words[:2] == ["system", "implements"] and len(words) == 3:
            break
        else:
            raise ValueError(f"{path}: expected a layout import or system implements PROFILE")
    else:
        raise ValueError(f"{path}: missing system implements PROFILE")
    headers.insert(0, f"module {path.stem} {digest}")
    procs = []
    for words in lines:
        match words:
            case ["const", name, a, op, b]:
                constants[name] = BITS[op](_number(a, constants), _number(b, constants))
            case ["const", name, value, *_]:
                constants[name] = int(value, 0)
            case ["proc", name, *params]:
                procs.append(Procedure(name, params, lines, constants))
            case ["machine", *_]:
                raise ValueError(f"{path}: only ordinary procedures are supported")
    for proc in procs:
        proc.composition = links.pop(proc.name, None)
    if links:
        raise ValueError(f"{path}: composition for unknown procedure {next(iter(links))}")
    return headers, procs


def candidate(modules: list[pathlib.Path]) -> str:
    """Return an unapproved v2 profile without a footer, in inventory order.

    Supply ordinary system modules including all callees. Layouts are
    direct imports. The digest also binds all transitive proof imports.
    """
    if not modules:
        raise ValueError("expected at least one system module")
    groups = [_module(path) for path in modules]
    procs = [p for _, group in groups for p in group]
    total = {}
    for p in procs:
        if p.name in total:
            raise ValueError(f"duplicate procedure: {p.name}")
        total[p.name] = p.direct.copy()
    # Iterate the entire graph so cross-module and recursive calls propagate
    # every effect without ordering constraints on declarations.
    changed = True
    while changed:
        changed = False
        for p in procs:
            for callee in p.calls:
                if callee not in total:
                    raise ValueError(f"{p.name}: unknown callee {callee}")
                if not total[callee] <= total[p.name]:
                    total[p.name].update(total[callee])
                    changed = True
    rows = ["architecture 2"]
    for headers, group in groups:
        rows.extend(headers)
        for p in group:
            rows.append(p.render(total[p.name]))
            if p.composition:
                rows.append(p.composition)
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    print(candidate([pathlib.Path(arg) for arg in sys.argv[1:]]), end="")
