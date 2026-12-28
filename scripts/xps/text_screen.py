"""Fixed-position Form console oracle for canonical P6 captures."""
import hashlib
import re


def geometry(image: bytes) -> tuple[int, int]:
    if not isinstance(image, bytes):
        raise ValueError('expected P6 bytes')
    header = re.match(rb'P6\n([1-9][0-9]{2,3}) ([1-9][0-9]{2,3})\n255\n', image)
    if not header:
        raise ValueError('invalid P6 header')
    width, height = map(int, header.groups())
    if not (640 <= width <= 4096 and 480 <= height <= 2160):
        raise ValueError('unsupported geometry')
    if len(image) != header.end() + width * height * 3:
        raise ValueError('incorrect raster length')

    return width, height


# Independent printable ASCII reference, seven biased rows per character.
_FONT = (
    b'00000004444404::00000:O::O::4?E>5N4AI248CA<B:DB=:442000024888428422248'
    b'0:E>E:0004O4000000048000O0000000004112448@>ACEIA>4<4444>>A1248ON11>11N'
    b'26:BO22O@@N11N68@NAA>O124888>AA>AA>>AA?12<00400400040048124842100O0O00'
    b'8421248>A12404>AEGF@>>AAOAAANAANAAN>@@@@@>NAAAAANO@@N@@OO@@N@@@?@@GAA?'
    b'AAAOAAA>44444>71111A>ABDHDBA@@@@@@OAKEEAAAAIECAAA>AAAAA>NAAN@@@>AAAEB='
    b'NAANDBA?@@>11NO444444AAAAAA>AAAAA:4AAAEEE:AA:4:AAAA:4444O1248@O>88888>'
    b'@@84421>22222>4:A0000000000O840000000>1?A?@@NAAAN00?@@@?11?AAA?00>AO@>'
    b'348N88800?A?1>@@FIAAA40<444>206222<@@BDHDB<44444>00NEEEE00NIAAA00>AAA>'
    b'00NAAN@00?AA?100FI@@@00?@>1N88N888600AAAA?00AAA:400AAEE:00A:4:A00AA?1>'
    b'00O248O34484434444444H44244H009F000'
)
_FONT_SHA256 = '03339b683d121d574464280c096f5f3714e53a01a30aa0f9c1647d5e240519a2'


def check(image: bytes, answer: str) -> dict:
    if (not isinstance(answer, str) or not re.fullmatch('[a-wyz]{2}[A-WYZ][a-wyz]', answer)
            or len(set(answer.lower())) != 4):
        raise ValueError('invalid terminal challenge')
    return _check(image, ('tty> ' + answer, 'OK ' + answer))


def prompt(image: bytes) -> dict:
    """Only the prompt and background may be visible after the silent read."""
    return _check(image, ('tty> ',))


def _scanline(line, dy):
    expected = bytearray(640 * 3)  # spaces and glyph margins stay black
    if 1 <= dy <= 14:
        for column, char in enumerate(line):
            bits = _FONT[7 * (ord(char) - 32) + (dy - 1) // 2] - 48
            for x in range(1, 6):
                if bits & (32 >> x):
                    p = 3 * (8 * column + x)
                    expected[p:p + 3] = b'\xff' * 3
    return expected


def prefix(image, row, text):
    """Only for synchronizing with external, version-dependent editor dialogs."""
    if (not 0 <= row < 25 or not 0 < len(text) <= 80 or
            not all(' ' <= c <= '~' for c in text)):
        raise ValueError('invalid text prefix')
    width, height = geometry(image)
    base = len(image) - (height - 48 - row*16) * width * 3
    n = len(text)*24
    for dy in range(16):
        start = base + dy*width*3
        if image[start:start+n] != _scanline(text, dy)[:n]:
            return False
    return True


def _check(image, lines):
    if hashlib.sha256(_FONT).hexdigest() != _FONT_SHA256:
        raise ValueError('terminal font reference changed')
    width, height = geometry(image)
    raster = len(image) - width * height * 3
    digest = hashlib.sha256()
    for y in range(400):
        line, dy = divmod(y, 16)
        expected = _scanline(lines[line] if line < len(lines) else '', dy)
        start = raster + (48 + y) * width * 3
        row = image[start:start + len(expected)]
        if row != expected:
            raise ValueError(f'text mismatch at screen row {48 + y}')
        digest.update(row)
    return dict(width=width, height=height, text_sha256=digest.hexdigest(), pixels=256000)
