"""Offline final-state oracle for a dedicated, initially zero synthetic BAR."""
import hashlib

if __package__:
    from . import text_screen
else:
    import text_screen


_SIZE = 32 << 20
_PITCH = 12288


def check(raw: bytes, answer: str) -> dict:
    if not isinstance(raw, bytes) or len(raw) != _SIZE:
        raise ValueError('expected 32 MiB BAR bytes')

    header = b'P6\n640 480\n255\n'
    view = bytearray(header) + bytearray(640 * 480 * 3)
    # Check each gap between painted spans, including the previous row's padding.
    end = 0
    for y in range(48, 448):
        start = y * _PITCH
        if raw.count(0, end, start) != start - end:
            raise ValueError('nonzero outside text region')
        end = start + 640 * 4
        if raw[start + 3:end:4] != bytes(640):
            raise ValueError('nonzero reserved byte')
        dst = len(header) + y * 1920
        for channel in range(3):
            view[dst + channel:dst + 1920:3] = raw[start + 2 - channel:end:4]
    if raw.count(0, end) != _SIZE - end:
        raise ValueError('nonzero after text region')

    result = text_screen.check(bytes(view), answer)
    return dict(result, width=2880, height=1800, pitch=_PITCH,
                raw_sha256=hashlib.sha256(raw).hexdigest())


def device(buses) -> dict:
    """Corroborate the assigned synthetic panel BAR in a query-pci reply."""
    return _device(buses, _SIZE)


def _device(buses, size):
    def field(record, key, kind=int):
        if type(record) is not dict or type(record.get(key)) is not kind:
            raise ValueError(f'invalid PCI {key}')
        return record[key]

    if type(buses) is not list:
        raise ValueError('invalid PCI buses')
    seen = set()
    matches = []
    for bus in buses:
        number = field(bus, 'bus')
        if number in seen:
            raise ValueError('duplicate PCI bus')
        seen.add(number)
        locations = set()
        for dev in field(bus, 'devices', list):
            location = field(dev, 'slot'), field(dev, 'function')
            if field(dev, 'bus') != number or location in locations:
                raise ValueError('inconsistent PCI topology')
            locations.add(location)
            identity = field(dev, 'id', dict)
            if (field(identity, 'vendor'), field(identity, 'device')) == (6966, 5):
                if (number != 0 or location != (9, 0)
                        or field(field(dev, 'class_info', dict), 'class') != 255):
                    raise ValueError('unexpected panel device')
                matches.append(dev)
    if len(matches) != 1:
        raise ValueError('expected one panel device')

    bars = [bar for bar in field(matches[0], 'regions', list) if field(bar, 'bar') == 2]
    expected = dict(prefetch=True, mem_type_64=True, bar=2, size=size,
                    address=549755813888, type='memory')
    if (len(bars) != 1 or bars[0].keys() != expected.keys()
            or any(field(bars[0], k, type(v)) != v for k, v in expected.items())):
        raise ValueError('unexpected panel aperture')
    return bars[0]
