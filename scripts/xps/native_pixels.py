"""Independent 5x7 row oracle for the centered 640x400 Form desktop.

The target uses packed low-bit-first masks. This checks whole RGB frames
(including gaps and empty cells), not screen titles or a serial success bit.
"""

FONT = {
    'A': (14, 17, 17, 31, 17, 17, 17),
    'B': (30, 17, 17, 30, 17, 17, 30),
    'C': (15, 16, 16, 16, 16, 16, 15),
    'D': (30, 17, 17, 17, 17, 17, 30),
    'E': (31, 16, 16, 30, 16, 16, 31),
    'F': (31, 16, 16, 30, 16, 16, 16),
    'G': (15, 16, 16, 19, 17, 17, 15),
    'H': (17, 17, 17, 31, 17, 17, 17),
    'I': (14, 4, 4, 4, 4, 4, 14),
    'J': (7, 2, 2, 2, 2, 18, 12),
    'K': (17, 18, 20, 24, 20, 18, 17),
    'L': (16, 16, 16, 16, 16, 16, 31),
    'M': (17, 27, 21, 21, 17, 17, 17),
    'N': (17, 25, 25, 21, 19, 19, 17),
    'O': (14, 17, 17, 17, 17, 17, 14),
    'P': (30, 17, 17, 30, 16, 16, 16),
    'Q': (14, 17, 17, 17, 21, 18, 13),
    'R': (30, 17, 17, 30, 20, 18, 17),
    'S': (15, 16, 16, 14, 1, 1, 30),
    'T': (31, 4, 4, 4, 4, 4, 4),
    'U': (17, 17, 17, 17, 17, 17, 14),
    'V': (17, 17, 17, 17, 10, 10, 4),
    'W': (17, 17, 17, 21, 21, 27, 17),
    'X': (17, 17, 10, 4, 10, 17, 17),
    'Y': (17, 17, 10, 4, 4, 4, 4),
    'Z': (31, 1, 2, 4, 8, 16, 31),
    '0': (14, 17, 19, 21, 25, 17, 14),
    '1': (4, 12, 4, 4, 4, 4, 14),
    '2': (14, 17, 1, 2, 4, 8, 31),
    '3': (30, 1, 1, 14, 1, 1, 30),
    '4': (2, 6, 10, 18, 31, 2, 2),
    '5': (31, 16, 16, 30, 1, 1, 30),
    '6': (14, 16, 16, 30, 17, 17, 14),
    '7': (31, 1, 2, 2, 4, 8, 8),
    '8': (14, 17, 17, 14, 17, 17, 14),
    '9': (14, 17, 17, 15, 1, 1, 14),
    ':': (0, 4, 4, 0, 4, 4, 0),
    '.': (0, 0, 0, 0, 0, 6, 6),
    '/': (1, 1, 2, 4, 8, 16, 16),
    '-': (0, 0, 0, 31, 0, 0, 0),
    '+': (0, 4, 4, 31, 4, 4, 0),
    ' ': (0,) * 7,
}
PAPER, DIM, MINT, PEACH = 0xf1f8fc, 0xaac1d6, 0x57e6be, 0xffbc8d


def _rgb(c):
    return c.to_bytes(3, 'big')


def free_value(frame, *, split=False):
    """Read the only variable field. Verify canonical formatting on redraw."""
    digits = {FONT[str(i)]: i for i in range(10)}
    number = 0
    for place in range(8):
        x = 588 - 12 * place
        rows = []
        for y in range(158, 172, 2):
            line = 0
            for i in range(5):
                p = 3 * (y * 640 + x + i * 2)
                if frame[p:p+3] == _rgb(PAPER):
                    line |= 16 >> i
            rows.append(line)
        if tuple(rows) not in digits:
            break
        number += digits[tuple(rows)] * 10**place
    low, high = (512, 1024) if split else (0, 512)
    if not low * 1024 < number < high * 1024 or number % 4:
        raise ValueError('conventional memory count outside the tested RAM layout')
    return number


def render(geometry, cores, block, stage, mode, *, tab=0, slot=1, note='', pos=None, free=0,
           cursor=(320, 200, 0), direct=False, audio=None, legacy=True):
    buf = bytearray(_rgb(0x0e1b2a) * (640 * 400))

    def rect(x, y, w, h, color):
        if not (0 <= x < x + w <= 640 and 0 <= y < y + h <= 400):
            raise ValueError('rectangle outside reference display')
        line = _rgb(color) * w
        for j in range(y, y+h):
            p = 3 * (640 * j + x)
            buf[p:p+len(line)] = line

    def text(x, y, value, ink=PAPER):
        for k, c in enumerate(value):
            for row, bits in enumerate(FONT[c]):
                for i in range(5):
                    if bits & (16 >> i):
                        rect(x + k*12 + 2*i, y + 2*row, 2, 2, ink)

    def metric(y, name, value):
        text(40, y, name, DIM)
        text(600 - 12*len(str(value)), y, str(value))

    rect(20, 17, 10, 16, MINT)
    if mode == 'preview':
        text(42, 17, 'FORM / PREVIEW')
        text(442, 17, 'X64 / VOLATILE', MINT)
        text(28, 365, 'N  NATIVE    Q  RETURN    1 2 3  PREVIEW', DIM)
    elif mode == 'challenge':
        text(42, 17, 'HANDOFF / NO RETURN', PEACH)
        if audio is not None:
            text(28, 365, 'ENTER  RUN HDA OUTPUT TEST     Q  CANCEL', PEACH)
        elif direct:
            text(28, 365, 'ENTER  RESET NVME AND READ     Q  CANCEL', PEACH)
        else:
            text(28, 365, 'ENTER  LEAVE UEFI              Q  CANCEL', PEACH)
    elif mode == 'live':
        text(42, 17, 'FORM / NATIVE')
        if cursor:
            text(478, 17, 'KEYS + MOUSE', MINT)
        else:
            text(442, 17, 'KEYBOARD POLLED', MINT)
        text(28, 365, '1 2 3  SWITCH   ESC  HOME          Q  HALT', DIM)
    elif mode == 'static' and not legacy:
        text(42, 17, 'FORM / NATIVE')
        text(535, 17, 'HALTED', PEACH)
        text(28, 365, 'CONTROLLER NOT ADVERTISED / HALTED', PEACH)
    elif mode == 'halt':
        text(42, 17, 'FORM / NATIVE')
        text(535, 17, 'HALTED', PEACH)
        text(28, 365, 'HALTED / POWER OFF TO RESTART', PEACH)
    else:
        raise ValueError('unknown UI mode')
    for i, label in enumerate(('1  SYSTEM', '2  STORAGE', '3  NOTES')):
        rect(20 + 200*i, 52, 198, 40, MINT if i == tab else 0x22364a)
        text(45 + 200*i, 64, label, 0x0a2534 if i == tab else DIM)
    rect(20, 100, 598, 245, 0x17283a)
    if tab == 0:
        metric(124, 'PREBOOT WORKERS', cores)
        metric(158, 'FREE KIB AT EXIT', free)
        metric(192, 'SCREEN WIDTH', geometry[0])
        metric(226, 'SCREEN HEIGHT', geometry[1])
        metric(260, '8042 ADVERTISED', int(legacy))
        label = 'PCI NVME READ STAGE' if direct and mode in ('live', 'halt') else 'NVME READ STAGE'
        if audio is not None and mode in ('live', 'halt'):
            metric(294, 'PCI HDA OUTPUT STAGE', audio)
        else:
            metric(294, label, stage)
    elif tab == 1:
        metric(124, 'BLOCK BYTES', block)
        metric(158, 'LBA COUNT', (16 << 20) // block if block else 0)
        if stage == 8:
            metric(192, 'GPT SLOT', slot)
            entries = {1: (256, 366), 127: (2048, 3002)}
            if slot in entries:
                metric(226, 'FIRST BLOCK', entries[slot][0])
                metric(260, 'LAST BLOCK', entries[slot][1])
            else:
                text(40, 226, 'UNUSED OR OUT OF RANGE', PEACH)
            text(40, 309, 'LEFT / RIGHT  CHANGE SLOT', MINT)
            if mode in ('live', 'halt') and cursor:
                for start, caption in ((384, 'PREV'), (496, 'NEXT')):
                    rect(start, 300, 98, 32, 0x22364a)
                    text(start + 25, 309, caption, MINT)
        else:
            text(40, 226, 'NO CHECKED PRIMARY GPT', PEACH)
            metric(260, 'NVME READ STAGE', stage)
    elif tab == 2:
        text(32, 118, 'VOLATILE TEXT / ESC BACK', MINT)
        for y in range(10):
            text(32, 152 + y*18, note[y*48:(y+1)*48])
        row, col = divmod(len(note) if pos is None else pos, 48)
        rect(32 + 12*col, 167 + 18*row, 10, 2, MINT)
    else:
        raise ValueError('unknown tab')
    if mode in ('preview', 'live') and cursor:
        x, y, pressed = cursor
        if not (0 <= x < 640 and 0 <= y < 400):
            raise ValueError('hotspot outside reference display')
        if x + 8 > 640:
            x -= 7
        if y + 8 > 400:
            y -= 7
        rect(x, y, 8, 8, 0x0a2534)
        rect(x+1, y+1, 6, 6, PEACH if pressed else 0xffffff)
    return bytes(buf)
