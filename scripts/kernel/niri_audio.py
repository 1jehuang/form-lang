"""Optional playback side of the hosted desktop test utility. No capture path."""
from array import array
from contextlib import contextmanager
import os
from pathlib import Path
import select
import struct
import subprocess
import sys
import time

TAG = 0xffff
_HEADER = struct.Struct('<HHI')
BLOCK = 3840  # 20 ms, 48 kHz, two interleaved signed 16-bit little-endian channels
_PERIOD_NS = 20_000_000
_COMMAND = ('/usr/bin/pw-cat', '--playback', '--raw', '--rate=48000', '--channels=2',
            '--format=s16', '--channel-map=FL,FR', '--latency=20ms', '-')


def stage(root, work, env):
    subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror',
                    Path(__file__).with_name('niri_play.c').resolve(), '-o', root / 'usr/bin/play'],
                   env=dict(env, TMPDIR=str(work)), cwd=work, check=True, timeout=30)


def consume(pending, frames, audio):
    """Consume one tagged desktop record, or wait for its already-bounded body."""
    tag, rows, size = _HEADER.unpack_from(pending)
    if audio is None or not frames or tag != TAG or rows or not 0 < size <= BLOCK or size % 4:
        raise ValueError('invalid or ungranted playback record')
    end = _HEADER.size + size
    if len(pending) < end:
        return False
    audio.write(pending[_HEADER.size:end])
    del pending[:end]
    return True


class _Player:
    def __init__(self, pipe):
        if sys.byteorder != 'little' or BLOCK > select.PIPE_BUF:
            raise RuntimeError('playback needs little-endian PCM and atomic pipe writes')
        os.set_blocking(pipe.fileno(), False)
        self.pipe = pipe
        self.due = 0
        self.dropped = 0

    def write(self, pcm):
        # Don't trust guest pacing. Allow up to eight packets of display jitter,
        # charging even short packets a full interval before doing sample work.
        now = time.monotonic_ns()
        due = max(now, self.due) + _PERIOD_NS
        if self.pipe.closed or due > now + 8 * _PERIOD_NS:
            self.dropped += 1
            return
        self.due = due
        # Limit peak to 1/16 full scale before PipeWire, not by changing any
        # host mixer setting. No file/container or metadata interpretation.
        quiet = array('h', (s >> 4 for s in memoryview(pcm).cast('h')))
        try:
            # Linux nonblocking pipe, <= PIPE_BUF: one whole packet or EAGAIN.
            os.write(self.pipe.fileno(), quiet)
        except BlockingIOError:
            self.dropped += 1
        except BrokenPipeError:
            self.pipe.close()
            self.dropped += 1


@contextmanager
def playback(enabled):
    if not enabled:
        yield None
        return
    with subprocess.Popen(_COMMAND, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL,
                          stderr=subprocess.DEVNULL, bufsize=0) as player:
        try:
            sink = _Player(player.stdin)
            yield sink
        finally:
            player.stdin.close()
            try:
                player.wait(timeout=.25)
            except subprocess.TimeoutExpired:
                player.kill()
    if sink.dropped or player.returncode:
        print(f'Form playback status {player.returncode}, {sink.dropped} packets dropped', file=sys.stderr)
