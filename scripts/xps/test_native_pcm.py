import json
import math
import struct
import unittest

if __package__:
    from .native_pcm import inspect, quiet
else:
    from native_pcm import inspect, quiet


def wav(pcm):
    return (b'RIFF' + struct.pack('<I', len(pcm) + 36) + b'WAVEfmt ' +
            struct.pack('<IHHIIHH', 16, 1, 2, 48000, 192000, 4, 16) +
            b'data' + struct.pack('<I', len(pcm)) + pcm)


def left(t):
    return 1024 - 32 * abs(((t + 32) % 128) - 64)


def signal(n=2048, phase=0, gain=1, quantize=round, shape=left,
           stereo=lambda t, x: (x, -x / 2)):
    return b''.join(struct.pack('<hh', *(quantize(gain * v) for v in stereo(t, shape(t))))
                    for t in range(phase, phase + n))


class Diagnostic(unittest.TestCase):
    def test_exact_window(self):
        for phase in range(128):
            result = inspect(wav(signal(phase=phase, gain=.15, quantize=math.floor)))
            self.assertEqual(result['periods_checked'], 16)
            self.assertEqual(result['frames'], 2048)
            json.dumps(result, allow_nan=False)

    def test_partial_and_gapped(self):
        silence = bytes(400)
        for gain in (.151, .333, .77, 1):
            fragment = signal(377, 25, gain)
            packet = signal(4096, 17, gain)
            result = inspect(wav(silence + fragment + silence + packet * 3 + silence))
            self.assertEqual(result['window_start'], 577)
            self.assertEqual(result['contiguous_frames'], 12288)
            self.assertAlmostEqual(result['peak'], gain * 1024, delta=1)

    def test_channels(self):
        for stereo in (lambda t, x: (-x / 2, x), lambda t, x: (x, x / 2),
                       lambda t, x: (x, 0), lambda t, x: (x, -x),
                       lambda t, x: (x, -left(t + 1) / 2)):
            with self.assertRaises(ValueError):
                inspect(wav(signal(stereo=stereo)))

    def test_shape_timing_and_gain(self):
        for shape in (lambda t: 512, lambda t: left(t * 2),
                      lambda t: left(t % 127), lambda t: left(t % 129),
                      lambda t: 1024 * math.sin(math.pi * t / 64),
                      lambda t: 1024 if t % 128 < 64 else -1024):
            with self.assertRaises(ValueError):
                inspect(wav(signal(shape=shape)))
        for pcm in (signal(gain=.1), signal(gain=1.1), signal() + signal(gain=.5),
                    (signal(1024) + bytes(64)) * 4, bytes(8192)):
            with self.assertRaises(ValueError):
                inspect(wav(pcm))

    def test_streaming_capture(self):
        good = wav(signal())
        stream = good[:4] + bytes(4) + good[8:40] + bytes(4) + good[44:]
        with self.assertRaises(ValueError):
            inspect(stream)
        self.assertFalse(inspect(good, capture=True)['zero_lengths'])
        self.assertTrue(inspect(stream, capture=True)['zero_lengths'])
        self.assertTrue(quiet(wav(b'')))
        self.assertTrue(quiet(wav(bytes(8192))))
        self.assertFalse(quiet(stream))
        for bad in (stream[:8] + good[8:], good[:8] + stream[8:],
                    stream[:-4], stream + b'x', stream[:44] + bytes(8192)):
            with self.assertRaises(ValueError):
                inspect(bad, capture=True)

    def test_framing(self):
        good = wav(signal())
        for i in range(44):
            with self.assertRaises(ValueError):
                inspect(good[:i] + bytes([good[i] ^ 1]) + good[i+1:])
        for bad in (b'', good[:-4], good + bytes(4), wav(signal(2047)),
                    wav(signal() + b'x'), wav(signal() + bytes(48000 * 30 * 4))):
            with self.assertRaises(ValueError):
                inspect(bad)


if __name__ == '__main__':
    unittest.main()
