"""Deterministic storage boundaries and framed-worker controls. No customer data."""
import asyncio
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build
import checkpoint
import volume

ACCOUNT, DEVICE = '1' * 64, '2' * 64
DATA = b'FRMDISK1' + (64).to_bytes(8, 'little') + bytes(72)
PROBE = dict(type='probe_env', working_dir='/home/jcode', wire_form_v1=True, id=1)
CALL = dict(type='call', id=2, name='write', input={}, session_id='s', message_id='m', tool_call_id='t')
# Local test double only. Produces one opaque synthetic vault envelope, not a VM.
STUB = '''#!/usr/bin/python3 -IBS
import json,os,sys,time
from pathlib import Path
assert sys.argv[1]=='workspace-worker' and os.environ.get('SECRET') is None
stage=Path(sys.argv[3]); req=json.loads(sys.stdin.readline()); n=req['id']
assert 'wire_form_v1' not in req
mode=req.get('input',{}).get('mode')
if mode == 'slow': time.sleep(30)
if req['type']=='probe_env':
    reply=dict(type='env_info',id=n,info={'working_dir':req['working_dir'],'arch':'x86_64','os':'linux'})
else:
    reply=dict(type='result',id=n,output='ok')
if mode=='wrong': reply['id']+=1
if mode=='kind': reply['type']='env_pong'
if mode=='background': reply['metadata']={'background':True}
if mode=='short': print('{',flush=True);sys.exit(0)
print(json.dumps(reply),flush=True)
assert not sys.stdin.read()
if mode=='extra':print('second')
if mode=='failed':sys.exit(126)
if mode=='pending': (stage/'form.pending').touch(mode=0o600)
path=stage/'form.volume'; path.touch(mode=0o600)
path.write_bytes(DATA if mode!='bad' else b'bad')
'''.replace('path.write_bytes(DATA', 'path.write_bytes(' + repr(DATA))


class State(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root = self.base / 'state'
        volume.initialize(self.root, ACCOUNT)

    def tx(self):
        return volume.transaction(self.root, ACCOUNT)

    def seq(self):
        return volume.restore(self.root, ACCOUNT)

    async def test_failures_on_both_sides_of_rename(self):
        for fail_at, expected in [(1, 0), (2, 1)]:
            with self.assertRaises(OSError):
                async with self.tx() as tx:
                    with volume.regular(tx.stage / 'form.volume', 'xb', 0) as f:
                        f.write(DATA)
                    with patch('volume.os.fsync', side_effect=[None] * (fail_at - 1) + [OSError()]):
                        tx.commit()
            self.assertEqual(self.seq(), expected)
        async with self.tx() as tx:
            self.assertEqual((tx.stage / 'form.volume').read_bytes(), DATA)
            tx.commit()
            with self.assertRaises(ValueError):
                tx.commit()
        self.assertEqual(self.seq(), 2)

    async def test_no_empty_restart_or_reassignment(self):
        with self.assertRaises(FileExistsError):
            volume.initialize(self.root, ACCOUNT)
        with self.assertRaises(ValueError):
            volume.restore(self.root, DEVICE)
        path = self.root / 'checkpoint'
        path.write_bytes(path.read_bytes()[:-1] + b'xx')
        with self.assertRaises(ValueError):
            self.seq()
        path.unlink()
        with self.assertRaises(FileNotFoundError):
            self.seq()

    async def test_device_and_single_writer(self):
        with volume.session(self.root, DEVICE), volume.session(self.root, DEVICE):
            with self.assertRaises(ValueError), volume.session(self.root, ACCOUNT):
                self.fail('two keys')
            async with self.tx():
                with self.assertRaises(TimeoutError):
                    async with asyncio.timeout(.12), self.tx():
                        self.fail('two writers')
        with volume.session(self.root, ACCOUNT):
            async with self.tx():
                self.assertEqual(self.seq(), 0)

    async def test_reclaim_abandoned_snapshot_not_head(self):
        stage = self.root / 'txn-zzzzzzzz'
        stage.mkdir(mode=0o700)
        (stage / 'form.volume').write_bytes(DATA)
        (self.root / 'publishing').write_bytes(DATA)
        async with self.tx() as tx:
            self.assertFalse(stage.exists())
            self.assertFalse(any(tx.stage.iterdir()))
            self.assertEqual(tx.generation, 0)

    async def test_recovery_requires_offline_matching_head(self):
        target = self.base / 'backup'
        with self.assertRaises(ValueError):
            checkpoint.inspect(self.root, ACCOUNT)  # no genesis as a recovery point
        async with self.tx() as tx:
            with volume.regular(tx.stage / 'form.volume', 'xb', 0) as f:
                f.write(DATA)
            tx.commit()
            with self.assertRaises(BlockingIOError):
                checkpoint.inspect(self.root, ACCOUNT)
        token = checkpoint.inspect(self.root, ACCOUNT)
        with volume.session(self.root, DEVICE), self.assertRaises(BlockingIOError):
            checkpoint.copy(self.root, ACCOUNT, token, target)
        with self.assertRaises(ValueError):
            checkpoint.copy(self.root, DEVICE, token, target)
        with patch('checkpoint.shutil.copyfileobj', return_value=None), self.assertRaises(ValueError):
            checkpoint.copy(self.root, ACCOUNT, token, target)
        self.assertFalse(target.exists())
        (self.root / 'publishing').write_bytes(b'partial')
        self.assertEqual(checkpoint.copy(self.root, ACCOUNT, token, target), token)
        self.assertEqual(checkpoint.inspect(target, ACCOUNT), token)
        self.assertEqual((target / 'device').read_bytes(), b'')
        self.assertFalse((target / 'publishing').exists())
        with self.assertRaises(ValueError):
            checkpoint.copy(self.root, ACCOUNT, token, target)
        async with self.tx() as tx:
            tx.commit()
        latest = checkpoint.inspect(self.root, ACCOUNT)
        with self.assertRaises(ValueError):
            checkpoint.copy(target, ACCOUNT, latest, self.base / 'restored')
        self.assertNotEqual(token, latest)
        self.assertEqual(self.seq(), 2)

    @contextmanager
    def channel(self, expected=0):
        image = self.base / 'image'
        if not image.exists():
            image.mkdir()
            (image / 'form-sandbox').write_text(build.controller(HERE.parents[1]))
            shutil.copyfile(HERE / 'volume.py', image / 'volume.py')
            (image / 'serve.py').write_text((HERE / 'serve.py').read_text() + '\nAPPROVAL = Path(__file__)\n')
            (image / 'form-os').write_text(STUB)
            (image / 'form-os').chmod(0o700)
        with subprocess.Popen([sys.executable, '-IBS', image / 'form-sandbox', self.root, ACCOUNT,
                               DEVICE, self.base], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, env=dict(SECRET='not-for-guest')) as p:
            try:
                def send(obj):
                    p.stdin.write(json.dumps(obj).encode() + b'\n')
                    p.stdin.flush()
                yield p, send
                p.stdin.close()
                self.assertEqual(p.wait(5), expected, p.stderr.read()[:128])
                self.assertEqual(p.stdout.read(), b'')
                self.assertEqual(p.stderr.read(), b'')
            finally:
                if p.poll() is None:
                    p.kill()

    def test_refuse_first_mutation_and_duplicate_ids(self):
        with self.channel(126) as (p, send):
            send(CALL)
            self.assertFalse(p.stdout.readline())
        self.assertEqual(self.seq(), 0)
        with self.channel(126) as (p, send):
            send(PROBE)
            self.assertEqual(json.loads(p.stdout.readline())['id'], 1)
            send(PROBE)
            self.assertFalse(p.stdout.readline())
        self.assertEqual(self.seq(), 1)

    def test_only_durable_reply(self):
        with self.channel() as (p, send):
            send(PROBE)
            self.assertEqual(json.loads(p.stdout.readline())['id'], 1)
            self.assertEqual(self.seq(), 1)
            send(CALL)
            self.assertEqual(json.loads(p.stdout.readline())['output'], 'ok')
            self.assertEqual(self.seq(), 2)

    def test_drain_blocks_next_warm_operation(self):
        with self.channel(126) as (p, send):
            send(PROBE)
            self.assertEqual(json.loads(p.stdout.readline())['id'], 1)
            (self.base / 'image/drain').symlink_to('absent')
            send(CALL)
            self.assertFalse(p.stdout.readline())
            self.assertEqual(self.seq(), 1)

    def test_bad_results_never_publish(self):
        for mode in ('wrong', 'kind', 'background', 'short', 'extra', 'failed', 'pending', 'bad'):
            with self.subTest(mode=mode), self.channel(126) as (p, send):
                send(PROBE)
                self.assertTrue(p.stdout.readline())
                generation = self.seq()
                send(dict(CALL, input=dict(mode=mode)))
                self.assertFalse(p.stdout.readline())
                self.assertEqual(self.seq(), generation)

    def test_cancel_and_health(self):
        with self.channel() as (p, send):
            send(PROBE)
            self.assertTrue(p.stdout.readline())
            send(dict(CALL, input=dict(mode='slow')))
            send(dict(type='probe_env', health_only=True, id=3))
            self.assertEqual(json.loads(p.stdout.readline())['id'], 3)
            send(dict(type='cancel', id=2))
            send(dict(CALL, id=4))
            self.assertEqual(json.loads(p.stdout.readline())['id'], 4)
            self.assertEqual(self.seq(), 2)


if __name__ == '__main__':
    unittest.main()
