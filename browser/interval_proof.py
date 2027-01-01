"""Quote a long unvisited interval without replacing it by padding.

The independent machine jobs still prove BmVerified on every procedure.
This second quotation reuses their frame and operand syntax, but checks
one unbroken interval's assembled bytes, positive sites and physical width.
"""
from . import machine_proof as machine


def _word(size):
    return f'(encDigit {machine.digit(size % 256)} {machine.digit(size // 256)})'


def _join(blocks):
    if len(blocks) == 1:
        return blocks[0]
    mid = len(blocks) // 2
    left, a = _join(blocks[:mid])
    right, b = _join(blocks[mid:])
    low = a % 256 + b % 256
    carry, digit = divmod(low, 256)
    proof = (f'(uiJoin {machine.digit(digit)} {machine.digit(carry)} {left} {right} '
             f'(refl Nat {_word(low)}))')
    return proof, a + b


def quote(work, job, segments):
    """Keep section boundaries for internal CALL targets, not new entries."""
    receipts, modules, declarations, sections = [], [], [], []
    lines = []

    def flush():
        module = f'Part{job}_{len(modules)}'
        (work / f'{module}.form').write_text('import IntervalProof\n' + '\n'.join(lines) + '\n', 'ascii')
        modules.append(f'import {module}')
        lines.clear()

    def section(label, images, texts, blocks):
        proof, size = _join(blocks)
        image = f'ug{label}'
        text = image + 'Text'
        name = image + 'Checked'
        declarations.extend([f'def {image} : SeImage := {machine.tree("seAppend", images)}',
                             f'def {text} : NList := {machine.tree("siJoin", texts)}',
                             f'theorem {name} : UiBlock {image} {text} {_word(size)} := {proof}'])
        receipts.append(name)
        return image, text, (name, size)

    index = 0
    for label, group in segments:
        images, texts, blocks = [], [], []
        for proc in group:
            start = 0
            # Split only the proof expressions. No CALL, RET or implicit
            # padding is inserted between two pieces of the same body.
            # Isolate the entry instruction too: observing even one byte
            # of a large bmImage may force the complete operand spine on
            # a failed conversion. Keep this boundary independently checkable.
            j = 0
            while j < len(proc.code):
                code = proc.code[j:j+(140 if index else 1)]
                j += len(code)
                width = sum(s.size for s in code)
                data = proc.data[start:start+width]
                start += width
                frame, image, text = f'ugF{index}', f'ugI{index}', f'ugT{index}'
                raw, block = f'ugRaw{index}', f'ugPart{index}'
                ops = machine.nested((f'lrNext so_{s.op}' for s in code), 'lrNil')
                fields = machine.nested((f'lcData ({machine.arguments(s, frame)})' for s in code), 'lcEnd')
                octets = machine.nested((f'ic{b:02x}' for b in data), 'nil')
                lines.extend([f'def {frame} : Nat := {machine.frame_size(proc)}',
                              f'def {image} : SeImage := bmImage ({ops}) ({fields})',
                              f'def {text} : NList := {octets}',
                              f'theorem ugLead{index} : Eq Nat (uiLead (seText {image})) (uiLead {text}) := '
                              f'refl Nat (uiLead {text})',
                              f'theorem {raw} : Eq NList (seText {image}) {text} := refl NList {text}',
                              f'theorem {block} : UiBlock {image} {text} {_word(width)} := '
                              f'uiPart {raw} (refl Nat {_word(width)}) decide'])
                images.append(image)
                texts.append(text)
                blocks.append((block, width))
                receipts.extend((f'ugLead{index}', raw, block))
                index += 1
                if sum(map(len, lines)) >= 80000:
                    flush()
            machine.require(start == len(proc.data), f'incomplete interval: {proc.name}')
        sections.append(section(label, images, texts, blocks))
    if lines:
        flush()
    section('Gap', *zip(*sections))
    (work / f'Job{job}.form').write_text('\n'.join(modules + declarations) + '\n', 'ascii')
    return tuple(receipts)
