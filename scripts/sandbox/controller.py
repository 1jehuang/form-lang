"""One authenticated Jcode channel. The publisher substitutes the Form-checked table.

Only framed data goes into a guest. No field selects a host file, argument, account,
worker binary or VM option. A lost receipt has unknown effects and is never retried.
"""
import asyncio
import contextlib
import json
import os
from pathlib import Path
import signal
import stat
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from volume import private, require, session, transaction
from serve import enabled

# @CHECKPOINT_TABLE@
OPEN, MATCHED, READY, DURABLE, DEAD = range(5)
REPLY, EXIT, SYNC, ABORT = range(4)
HOME = '/home/jcode'
TOOLS = {'read', 'write', 'edit', 'apply_patch', 'agentgrep', 'bash'}
EXPECTED = {'probe_env': 'env_info', 'call': 'result', 'run_hook': 'hook_result'}
LIMIT = 4 << 20
RESPONSE_LIMIT = 8 << 20
CHANNEL_LIMIT = 256 << 20
MAX_PENDING = 16
MAX_FRAMES = 4096
IDLE = 180
DEADLINE = 600


def distinct(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs))
    return obj


def decode(line):
    frame = json.loads(line.decode('utf-8'), object_pairs_hook=distinct,
                       parse_constant=lambda _: require(False))
    require(type(frame) is dict and type(frame['id']) is int and 0 < frame['id'] < 1 << 64)
    return frame


def encode(frame):
    return json.dumps(frame, ensure_ascii=False, allow_nan=False, separators=(',', ':')).encode() + b'\n'


def validate(frame):
    kind = frame['type']
    require(kind in EXPECTED)
    # This endpoint deliberately stays on the gateway's JSON-lines protocol.
    # Never let the guest negotiate a codec across the checkpoint supervisor.
    cwd = frame.get('working_dir') or HOME
    require(isinstance(cwd, str) and len(cwd) <= 4096 and '\0' not in cwd)
    require(cwd == HOME or (cwd.startswith(HOME + '/') and '..' not in cwd.split('/')))
    base = {'type', 'id', 'working_dir'}
    if kind == 'probe_env':
        require(frame.keys() <= base | {'wire_form_v1', 'health_only'})
        require(type(frame.pop('wire_form_v1', False)) is bool)
        require(type(frame.get('health_only', False)) is bool)
    elif kind == 'call':
        require(frame.keys() <= base | {'name', 'input', 'session_id', 'message_id', 'tool_call_id'})
        require(frame['name'] in TOOLS and isinstance(frame['input'], dict))
        for field in ('session_id', 'message_id', 'tool_call_id'):
            require(isinstance(frame[field], str) and len(frame[field]) <= 4096)
        # Background futures belong to the gateway, never to a disposable guest.
        require(frame['input'].get('run_in_background') in (None, False))
    else:
        require(frame.keys() <= base | {'command', 'stdin_json', 'timeout_ms'})
        require(isinstance(frame['command'], str) and isinstance(frame['stdin_json'], str))
        require(type(frame['timeout_ms']) is int and 0 < frame['timeout_ms'] <= DEADLINE * 1000)
    frame['working_dir'] = cwd
    return frame


def receipt(request, line):
    reply = decode(line)
    require(reply['id'] == request['id'] and reply['type'] == EXPECTED[request['type']])
    if reply['type'] == 'env_info':
        info = reply['info']
        require(info['os'] == 'linux' and info['arch'] == 'x86_64'
                and info['working_dir'] == request['working_dir'])
        # Do not announce status, a different codec or host telemetry.
        return encode(dict(type='env_info', id=reply['id'], info=info))
    if reply['type'] == 'result':
        require(isinstance(reply['output'], str) and isinstance(reply.get('error'), (str, type(None))))
        meta = reply.get('metadata')
        require(not (isinstance(meta, dict) and meta.get('background')))
    else:
        out = reply['outcome']
        require(type(out['exit_code']) is int and -(1 << 31) <= out['exit_code'] < 1 << 31)
        require(all(isinstance(out[k], str) for k in ('stdout', 'stderr')) and type(out['timed_out']) is bool)
    return encode(reply)


async def guest(tx, scratch, frame):
    # The adapter gets a writable staging copy, NOT the live state directory.
    # Its shell inherits the writer lock, the KVM process closes it on entry.
    start = asyncio.create_task(asyncio.create_subprocess_exec(
        ROOT / 'form-os', 'workspace-worker', ROOT / 'jcode', tx.stage,
        stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.DEVNULL, cwd=scratch, pass_fds=(tx.lock,),
        env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(scratch), 'LANG': 'C'},
        start_new_session=True, limit=RESPONSE_LIMIT))
    proc = None
    phase = OPEN
    try:
        proc = await asyncio.shield(start)
        data = encode(frame)
        require(len(data) <= LIMIT)
        proc.stdin.write(data)
        await proc.stdin.drain()
        # EOF cancels outstanding work in Jcode. Half-close only AFTER its
        # terminal answer. No raw guest output is ever copied to the client.
        line = await proc.stdout.readuntil(b'\n')
        require(len(line) <= RESPONSE_LIMIT)
        answer = receipt(frame, line)
        require(len(answer) <= RESPONSE_LIMIT)
        phase = GATE[REPLY][phase]
        require(phase == MATCHED)
        proc.stdin.close()
        await proc.stdin.wait_closed()
        require(not await proc.stdout.read(1))
        require(await proc.wait() == 0)
        phase = GATE[EXIT][phase]
        require(phase == READY)
        # Give an already queued cancellation a chance before the synchronous
        # file + directory sync. After rename there is no rollback promise.
        await asyncio.sleep(0)
        tx.commit()
        phase = GATE[SYNC][phase]
        require(phase == DURABLE)
        return answer
    finally:
        if phase != DURABLE:
            require(GATE[ABORT][phase] == DEAD)
        # Cancellation can arrive before create_subprocess_exec returns.
        if proc is None:
            proc = await start
        if proc.returncode is None:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.stdin.close()
            # Drain a paused pipe as well. Never wait on a full stdout buffer.
            async with asyncio.timeout(5):
                await asyncio.gather(proc.stdout.read(), proc.wait())


class Channel:
    def __init__(self, root, account, scratch):
        self.root, self.account, self.scratch = root, account, scratch
        self.pending = {}
        self.seen = set()
        self.queued = self.sent = self.received = 0
        self.ready = False
        self.writer = asyncio.Lock()
        self.serial = asyncio.Lock()

    async def send(self, data):
        self.sent += len(data)
        require(self.sent <= CHANNEL_LIMIT)
        async with self.writer, asyncio.timeout(15):
            view = memoryview(data)
            while view:
                try:
                    view = view[os.write(1, view):]
                except BlockingIOError:
                    loop = asyncio.get_running_loop()
                    done = loop.create_future()
                    loop.add_writer(1, lambda: None if done.done() else done.set_result(None))
                    try:
                        await done
                    finally:
                        loop.remove_writer(1)

    async def run(self, frame):
        async with asyncio.timeout(DEADLINE), self.serial:
            async with transaction(self.root, self.account) as tx:
                # A drain permits a VM already running to finish, not another
                # launch on a warm channel or a request queued behind a writer.
                enabled()
                with tempfile.TemporaryDirectory(dir=self.scratch) as work:
                    answer = await guest(tx, work, frame)
            # Never cancel a partial transport write. Cancellation after this
            # point races delivery of an already committed result.
            self.pending.pop(frame['id'], None)
            self.ready = True
            await self.send(answer)

    def finished(self, number, size):
        self.pending.pop(number, None)
        self.queued -= size

    async def read(self, reader, jobs):
        for _ in range(MAX_FRAMES):
            async with asyncio.timeout(IDLE if not self.pending else DEADLINE):
                line = await reader.readline()
            if not line:
                # The channel died. No draining queued mutations or replay.
                for task in list(self.pending.values()):
                    if not task.cancelling():
                        task.cancel()
                return
            self.received += len(line)
            require(line.endswith(b'\n') and len(line) <= LIMIT and self.received <= CHANNEL_LIMIT)
            frame = decode(line)
            number = frame['id']
            if frame['type'] == 'cancel':
                require(set(frame) == {'type', 'id'})
                job = self.pending.get(number)
                if job and not job.cancelling():
                    job.cancel()
                continue
            require(number not in self.seen)
            self.seen.add(number)
            validate(frame)
            if not self.ready:
                require(frame['type'] == 'probe_env' and not frame.get('health_only') and not self.pending)
            if frame.get('health_only'):
                # A health probe measures the channel, never guest data or
                # filesystem health. The initial probe always ran in a real VM.
                await self.send(encode(dict(type='env_info', id=number,
                                            info=dict(os='linux', arch='x86_64', hostname=None,
                                                      working_dir=None, git_branch=None))))
                continue
            self.queued += len(line)
            require(len(self.pending) < MAX_PENDING and self.queued <= 2 * LIMIT)
            task = jobs.create_task(self.run(frame))
            self.pending[number] = task
            task.add_done_callback(lambda _, n=number, size=len(line): self.finished(n, size))
        raise ValueError('channel budget exhausted')

    async def serve(self):
        loop = asyncio.get_running_loop()
        reader = asyncio.StreamReader(limit=LIMIT)
        transport, _ = await loop.connect_read_pipe(lambda: asyncio.StreamReaderProtocol(reader), sys.stdin.buffer)
        os.set_blocking(1, False)
        try:
            async with asyncio.timeout(4 * 3600), asyncio.TaskGroup() as jobs:
                await self.read(reader, jobs)
        finally:
            transport.close()


def main(state, account, device, temp):
    os.umask(0o077)
    require(os.geteuid() != 0 and all(stat.S_ISFIFO(os.fstat(fd).st_mode) for fd in (0, 1)))
    private(temp)
    with session(state, device):
        asyncio.run(Channel(state, account, temp).serve())


if __name__ == '__main__':
    try:
        require(len(sys.argv) == 5)
        main(Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path(sys.argv[4]))
    except Exception:
        # No raw request, exception detail, guest path or operator identity on SSH.
        sys.exit(126)
