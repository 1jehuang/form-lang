"""Smaller import closures for the additional joined execution replays.

Only the pinned Machine imports contain candidates. No term, proof, import,
quotation, system procedure or flow is synthesized here. Keep entire source
spans and native constructor families. Both library digests are fixed, and
the stock checker still has to prove the full job on this build's bytes.
"""
from hashlib import sha256
import re

from . import machine_proof as machine, proof_sources

# Sorted sibling files, in the same format as machine.stage. Not a receipt.
PIN = '0a70031a57e32b916e962e9f7cc43e55a4aab2ca31169de2da1d1371690e6d63'
ENTRY_PIN = '0af982ceef31d8d929e603e9602a06bead3dde95591a7f9bed4c3cb710a0f7b9'
ARGUMENT_PIN = '673cae29272b30ff8546ebc540b94ee59d20391deeff6a764c6f18f724ced0ca'
DISPATCH_PIN = '5cba5e3ac763e42332472b824f47e709e76125c639822d7b662fe7f1215aadd3'
CANVAS_PIN = '0773cb28f3bf3c012c8364fe866656992c0236b4b83acc66ff9cf2107787e13f'
ACTIVE_PIN = 'dc4fe341fbaa966a2a3434f64b2550bf6a264ea2158141fbe839b04a91038412'
CALLED_PIN = '2ea2865e44688fb342d9bfca7ec4d3cebe914e4ff20d5e64bcfdb71c0de0fd0d'
DRAW_PIN = '3c735591c8ae16eb15b5031f18bdf93f2510cdef8e36fcc56e054b4e97be770f'
FIRST_PIN = '36703b4867188b08ff52c2a2eb4fde65baae7752268b7aa85ec79f51a2eb7de1'
DRAW_PAIR_PIN = 'e7fe8934230dd4f5903fc6389382b7e490b085342004a10d4260130df2a79e74'
NAME_PIN = '6b2371fbeaf1ff0b22770c4487ea266eaeaa10f15060511444dacb9435d5b25b'
FILL_GAP_PIN = '7d743935f22c8e2d7c05c8a73d78f9058b621353072e45a93cab9473aefe91b4'
NAME_GAP_PIN = 'a31715db51106382707c8ae61fd11969b82ea2918a6fa69129ff4003565b3a7c'
LIFT_SITES_PIN = '8ff060ffd28a8d5d90978d75c44dee6b07eacb149aea0e7fccb344e06ea681b7'
LIFT_PIN = '5918e80fed1b6cc5cf0a8b7219be4397fed6d976ff2416214ae48febb347a7ea'
WHITE_SITES_PIN = '553ad266bb54ccea94c648e47a20e73688e7efb70d99267dd6c1101799580363'
WHITE_START_PIN = '7fc81d5136d41d2f774af3bc26be279528339cdfecb01c6703799deccb955ed7'
SEARCH_PIN = '5cfc9aa95b60d8c829984024cfa541dcba2c0390aee2995ddb354f0f29d70c4e'
CLEAR_SOURCE_PIN = '8549ccc2f15ff5ae0b97ad7b91dd34efb86b6214026fe4725ef6f72f53ea1440'
CLEAR_RUN_PIN = '06c75f2f424bd0043da02dc6eb6e01b1d54f381fa2ca283c038dfb787592a500'
CLEAR_END_PIN = 'bb37603b2a0ace9d9e98b24667e594991fd7e6b07ecd3324fa39b4ac39f2561d'
WHOLE = {'Machine', 'Native', 'Equality', 'TsoLogic'}
DECL = re.compile(rb'^(?:def|theorem) (\w+)\b', re.M)


def _digest(files):
    digest = sha256()
    for name, data in sorted(files.items()):
        digest.update(name.encode('ascii') + b'.form\0' + data + b'\0')
    return digest.hexdigest()


def _words(data):
    # Overapproximate: a local shadow or a name in a type may keep more.
    return set(re.findall(rb'\w+', re.sub(rb'#[^\n]*', b'', data)))


def _spans(data, uses):
    """The reviewed plain dialect has one unindented header per declaration."""
    parts = re.split(rb'(?m)(?=^(?:def|theorem) )', data)
    head = parts[0]
    blocks = []
    family = None
    for block in parts[1:]:
        match = DECL.match(block)
        if not match or match[1] in uses:
            raise ValueError('invalid or duplicate library declaration')
        name = match[1]
        uses[name] = _words(block) - {name}
        blocks.append((name, block))
        if b'%type' in block:
            family = name
        elif b'%ctor' in block:
            if family not in uses[name]:
                raise ValueError('unexpected library constructor family')
            uses[family].add(name)
        else:
            family = None
    for line in data.splitlines():
        if line and not line.startswith((b'#', b' ', b'\t')) and not DECL.match(line):
            if not re.fullmatch(rb'import \w+', line) or line + b'\n' not in head:
                raise ValueError('unsupported library declaration or late import')
    return head, blocks


def stage(work, entry, dest):
    """Use fresh siblings, never modifying the complete staged gates."""
    _, library = proof_sources.resolve(work, 'Machine')
    machine.require(_digest(library) == machine.PIN, 'unreviewed input to joined replay')
    files = {}
    for root in ('Types', 'FrameTypes', entry):
        files.update(proof_sources.resolve(work, root)[1])
    machine.require(library.keys() <= files.keys(), 'missing machine proof in joined replay')
    spans, uses, roots = {}, {}, set()
    for module, data in files.items():
        if module in library and module not in WHOLE:
            spans[module] = _spans(data, uses)
        else:
            roots.update(_words(data))

    live = roots & uses.keys()
    pending = list(live)
    while pending:
        fresh = (uses[pending.pop()] & uses.keys()) - live
        live.update(fresh)
        pending.extend(fresh)
    for module, (head, blocks) in spans.items():
        files[module] = head + b''.join(block for name, block in blocks if name in live)
    reviewed = {'PairBoth': PIN, 'ClipFull': ENTRY_PIN, 'PaintAgreement': ARGUMENT_PIN,
                'PaintDispatch': DISPATCH_PIN, 'CanvasLoaded': CANVAS_PIN,
                'CanvasActive': ACTIVE_PIN, 'CanvasCalled': CALLED_PIN,
                'DrawLoaded': DRAW_PIN, 'DrawFirst': FIRST_PIN, 'DrawResident': DRAW_PAIR_PIN,
                'NameLoaded': NAME_PIN, 'LiftWidth': FILL_GAP_PIN, 'TagWidth': NAME_GAP_PIN,
                'LiftResident': LIFT_SITES_PIN, 'LiftAgreement': LIFT_PIN,
                'LiftLinked': WHITE_SITES_PIN, 'LiftBegin': WHITE_START_PIN, 'LiftFrom': LIFT_PIN,
                'TagLoaded': SEARCH_PIN, 'ClearHead': CLEAR_SOURCE_PIN, 'ClearWhite': WHITE_START_PIN,
                'ClearFrom': CLEAR_RUN_PIN, 'ClearReturn': CLEAR_END_PIN}.get(entry)
    machine.require(reviewed is not None, 'unknown joined proof root')
    machine.require(_digest({name: files[name] for name in library}) == reviewed,
                    'joined machine projection differs from review')
    for module, data in files.items():
        (dest / f'{module}.form').write_bytes(data)
