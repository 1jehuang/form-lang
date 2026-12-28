"""In-memory checker for the controller diagnostic, not a general WAV reader."""
from struct import Struct

_HEADER = Struct('<4sI4s4sIHHIIHH4sI')
_FRAME = Struct('<hh')
_MAX_FRAMES = 48_000 * 30
_REQUIRED = 2048


def _body(data, capture):
    if not isinstance(data, bytes) or not _HEADER.size <= len(data) <= _HEADER.size + 4 * _MAX_FRAMES:
        raise ValueError('invalid WAV type or size')
    size = len(data) - _HEADER.size
    if size % 4:
        raise ValueError('unaligned PCM')
    # In a fresh file-only QEMU capture after a successful QMP quit, some
    # backends leave both length fields at zero. Only in that case, measure
    # from this bounded file's EOF. Never tolerate a partial size update.
    header = _HEADER.unpack_from(data)
    lengths = header[1], header[-1]
    streaming = capture and lengths == (0, 0)
    if not streaming and lengths != (len(data) - 8, size):
        raise ValueError('inconsistent WAV sizes')
    if header != (b'RIFF', lengths[0], b'WAVE', b'fmt ', 16, 1, 2, 48000,
                  192000, 4, 16, b'data', lengths[1]):
        raise ValueError('expected 48 kHz stereo PCM16 WAV')
    return memoryview(data)[_HEADER.size:], streaming


def quiet(data: bytes) -> bool:
    """A refusal must not emit a single nonzero sample."""
    pcm, _ = _body(data, True)
    return not any(pcm)


def inspect(data: bytes, *, capture=False) -> dict:
    """Require canonical PCM and sixteen uninterrupted periods at one gain.

    Estimate gain from the largest absolute left sample. With <=1 count
    rounding on both the peak and each sample, prediction error is <=2.
    Even the lowest admitted peak has step size >4, so decoding a level
    is unambiguous. Silence decodes as zero but cannot advance a ramp.
    """
    pcm, streaming = _body(data, capture)
    size = len(pcm)
    if size < 4 * _REQUIRED:
        raise ValueError('short PCM')
    peak = max(abs(left) for left, _ in _FRAME.iter_unpack(pcm))
    if not 152 <= peak <= 1025:
        raise ValueError('left peak outside diagnostic gain range')

    previous = direction = run = longest = start = 0
    for i, (left, right) in enumerate(_FRAME.iter_unpack(pcm)):
        level = (32 * left + peak // 2) // peak
        predicted = level * peak
        if abs(32 * left - predicted) > 64 or abs(64 * right + predicted) > 128:
            raise ValueError(f'inconsistent gain or stereo sample at frame {i}')

        # At arbitrary phase either initial slope is possible. Once known,
        # slope can reverse only at the endpoints, where it must reverse.
        step = level - previous
        if not run or abs(step) != 1:
            run = 1
            direction = 0
        else:
            expected = -direction if abs(previous) == 32 else direction
            run = run + 1 if expected in (0, step) else 2
            direction = step
        previous = level
        if run > longest:
            longest = run
            start = i + 1 - run
    if longest < _REQUIRED:
        raise ValueError('no contiguous 2048-frame diagnostic window')
    return dict(zero_lengths=streaming, frames=size // 4, peak=peak, gain=peak / 1024,
                window_start=start, contiguous_frames=longest,
                periods_checked=longest // 128)
