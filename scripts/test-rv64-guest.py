#!/usr/bin/env python3
"""Exercise QMP startup with a real bound socket and no guest instructions."""
from io import BytesIO
import os
from pathlib import Path
import socket
import tempfile
import unittest
from unittest.mock import Mock, patch

from rv64_guest import halted


class MonitorStartup(unittest.TestCase):
    def stalled(self, status, times, error):
        # Freeze QEMU between bind and listen. No scheduling luck required.
        process = Mock(stderr=BytesIO(b'guest exited'))
        process.poll.side_effect = status
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                socket.socket(socket.AF_UNIX) as server, \
                patch('rv64_guest.subprocess.Popen', return_value=process), \
                patch('rv64_guest.time.monotonic', side_effect=times):
            server.bind(str(Path(tmp) / 'q'))
            with self.assertRaisesRegex(RuntimeError, error):
                with halted('unused', Path(tmp), []):
                    self.fail('accepted a guest without a monitor')
        process.terminate.assert_called_once()
        process.wait.assert_called_once()
        self.assertTrue(process.stderr.closed)

    def test_exit_after_bind(self):
        self.stalled([None, 1], [0, 1], 'guest exited')

    def test_retry_keeps_original_deadline(self):
        self.stalled([None, None], [0, 1, 61], 'monitor did not start')


if __name__ == '__main__':
    unittest.main()
