"""Host-only, explicit public-root import. The desktop VM never gets TCP."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import sys
from threading import Event
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'xps'))
import https_guest
sys.path.pop(0)


# Same six bytes as niri_desktop.EVENT. Never treat response bytes as a kind,
# a key code, a path, a format string or a request from the desktop VM.
CONTROL = struct.Struct('<BBI')
DATA = struct.Struct('<BB4s')
CHUNK = (4096 // DATA.size) * DATA.size


def public_root(url):
    """argparse syntax check only. No resolution until the host shortcut."""
    try:
        https_guest.hostname(url)
    except https_guest.Refused as exc:
        raise argparse.ArgumentTypeError(str(exc)) from None
    return url


def _frame(body):
    if not isinstance(body, bytes) or len(body) > https_guest.LIMIT:
        raise ValueError('invalid web payload')
    wire = bytearray(CONTROL.pack(6, 0, len(body)))
    for offset in range(0, len(body), 4):
        part = body[offset:offset + 4]
        wire.extend(DATA.pack(7, len(part), part))
    wire.extend(CONTROL.pack(8, 0, zlib.crc32(body)))
    return bytes(wire)


def _download(url, cancel):
    _, body, _ = https_guest.fetch(url, cancel=cancel)
    return _frame(body)


class Web:
    """One immutable grant per viewer. Only request() can start a job."""
    def __init__(self, url):
        self._url = public_root(url) if url is not None else None
        self._cancel = Event()
        self._pool = ThreadPoolExecutor(max_workers=1)
        self._job = self._pending = None
        self.status = 'Ctrl+Alt+H: import HTTPS'

    def __enter__(self):
        return self if self._url is not None else None

    def cancel(self):
        self._cancel.set()

    def __exit__(self, *exc):
        self.cancel()
        self._pool.shutdown(wait=True, cancel_futures=True)

    def request(self):
        if (self._url is None or self._cancel.is_set() or self._job is not None
                or self._pending is not None):
            return False
        self._job = self._pool.submit(_download, self._url, self._cancel)
        self.status = 'Fetching HTTPS'
        return True

    def pump(self, events):
        """GTK tick: no wait, guest output, implicit requests or queue growth under backpressure."""
        if self._cancel.is_set():
            return
        if self._job is not None and self._job.done():
            job, self._job = self._job, None
            try:
                self._pending = memoryview(job.result())
            except Exception:
                # Never echo resolver strings, peer, URL or response data.
                self.status = 'HTTPS failed | Ctrl+Alt+H: retry'
                return
            self.status = 'Queueing /tmp/web.html'
        # Limit queued web traffic to <8 KiB of the 64 KiB input queue.
        # Ordinary events can interleave between complete data records.
        if self._pending is not None and len(events) < 4096:
            events.extend(self._pending[:CHUNK])
            self._pending = self._pending[CHUNK:]
            if not self._pending:
                self._pending = None
                # One-way pipe: queued is not an acknowledgement of a write.
                self.status = 'Queued /tmp/web.html | Ctrl+Alt+H: refresh'
