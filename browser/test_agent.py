"""One real stdio tab per test. No display, web service or script replay."""
from contextlib import contextmanager
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Timer
import unittest

from PIL import Image

if __package__:
    from . import build
    from .test_browser import BROWSER
else:
    import build
    from test_browser import BROWSER


def reply(proc, command=None):
    if command is not None:
        line = command if isinstance(command, bytes) else command.encode()
        proc.stdin.write(line + b'\n')
        proc.stdin.flush()
    line = proc.stdout.readline(1 << 20)
    if not line.endswith(b'\n'):
        raise ValueError('Missing or oversized agent reply')
    state = json.loads(line)
    if command == 'screenshot':
        n = state['png_bytes']
        if not 0 < n <= 64 << 20:
            raise ValueError('Bad image size')
        with Image.open(BytesIO(proc.stdout.read(n))) as image:
            if image.size != (state['width'], state['height']) or image.mode != 'RGBA':
                raise ValueError('Wrong viewport')
            state['pixels'] = image.tobytes()
    return state


def item(state, label):
    found, = [c for c in state['controls'] if c['label'] == label]
    return found


def ref(state, label):
    return item(state, label)['ref']


class AgentTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.start = self.work / 'index.html'

    @contextmanager
    def agent(self, *args, binary=BROWSER, mode='--agent'):
        with subprocess.Popen([binary, mode, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, cwd=self.work, env={'LC_ALL': 'C'}) as p:
            timeout = Timer(25, p.kill)
            timeout.start()
            try:
                yield lambda cmd=None: reply(p, cmd)
                out, err = p.communicate(b'quit\n', timeout=5)
                self.assertEqual((p.returncode, out, err), (0, b'', b''))
            finally:
                timeout.cancel()
                if p.poll() is None:
                    p.kill()

    def pixels(self, actions):
        png = self.work / 'ordinary.png'
        args = [BROWSER, '--size', '390x680', '--snapshot', png]
        for action in actions:
            args.extend(['--action', action])
        subprocess.run(args, check=True, timeout=10)
        with Image.open(png) as im:
            return im.convert('RGBA').tobytes()

    def test_form_plan_is_a_fixed_vocabulary_not_an_observation(self):
        self.start.write_text('''<title>canary-title</title><form method=POST action="/canary-path">
          <input type=hidden name=email value=canary-hidden>
          <input type=password name=email value=canary-password>
          <label>canary-label<input name=First_Name value=canary-default required></label>
          <input type=email name=canary-email><input type=tel name=canary-tel>
          <input type=date name=canary-date autocomplete=bday>
          <input name=canary-address autocomplete="shipping address-line1">
          <input name=email autocomplete=off><input name=email autocomplete=one-time-code>
          <input name=email autocomplete=cc-number><input name=email form=canary-owner>
          <input name=email readonly><input name=email disabled><input name=ssn>
          <div hidden><input type=email name=canary></div>
          <fieldset disabled><input name=firstname></fieldset>
          <input name=email style="display:none"><input type=file name=email>
          </form><form><input name=zip></form><input name=phone>''')
        out = subprocess.run([BROWSER, '--form-plan', self.start], capture_output=True,
                             timeout=10, check=True)
        self.assertEqual(out.stderr, b'')
        self.assertNotIn(b'canary', out.stdout)
        plan = json.loads(out.stdout)
        self.assertEqual(set(plan), {'ok', 'schema', 'revision', 'fields', 'truncated'})
        self.assertEqual(plan['schema'], 'form.plan.v1')
        self.assertFalse(plan['truncated'])
        self.assertEqual([f['kind'] for f in plan['fields']], [
            'given-name', 'email', 'tel', 'bday', 'address-line1', 'postal-code'])
        self.assertEqual(plan['fields'][0], dict(input=2, kind='given-name', by='name',
                                                 token='first_name', required=True, post=True))
        self.assertFalse(plan['fields'][-1]['post'])
        with self.agent(self.start) as ask:
            state = ask()
            self.assertEqual(ask('form-plan'), plan)
            self.assertEqual(ask('observe'), state)
            changed = ask('fill ' + ref(state, 'canary-label') + ' canary-new')
            self.assertEqual(ask('form-plan'), dict(plan, revision=changed['revision']))
        for option in ('--dump', '--agent', '--online'):
            bad = subprocess.run([BROWSER, '--form-plan', self.start, option],
                                 capture_output=True, timeout=5)
            self.assertEqual((bad.returncode, bad.stdout), (2, b''))

    def test_form_plan_marks_overflow_instead_of_appearing_complete(self):
        self.start.write_text('<form>' + '<input name=email>' * 65 + '</form>')
        out = subprocess.check_output([BROWSER, '--form-plan', self.start], timeout=10)
        plan = json.loads(out)
        self.assertTrue(plan['truncated'])
        self.assertEqual([f['input'] for f in plan['fields']], list(range(64)))

    def test_native_entry_counts_no_eager_raster_or_replay(self):
        binary = self.work / 'instrumented'
        hooks = ['fk_3_brParse', 'fk_1_brLayout', 'fk_2_brRun', 'fk_4_brEdit',
                 'fk_4_brActivate', 'fk_1_brPaint', 'fk_5_brSelected']
        build.link(self.work, binary, (build.HERE / 'tests/agent_counts.c',
                                      *('-Wl,--wrap=' + name for name in hooks)))
        with self.agent(BROWSER.parent / 'pages/workshop.html', binary=binary) as ask:
            def counts():
                return list(map(int, ask('selection')['selection'].split()))
            state = ask()
            self.assertEqual(counts()[5:], [0, 0])
            state = ask('fill ' + ref(state, 'species') + ' Heron')
            state = ask('click ' + ref(state, 'Count one'))
            self.assertIn('Heron: 1', state['text'])
            for cmd in ('resize:500x360', 'scroll:50', 'find:one', 'select-all', 'observe'):
                self.assertTrue(ask(cmd)['ok'])
            before = counts()
            self.assertGreater(before[1], 0)
            self.assertEqual(before, [1, before[1], 1, 1, 1, 0, 0])
            for i in (1, 2):
                ask('screenshot')
                ask('observe')
                self.assertEqual(counts(), before[:5] + [i, 0])
            ask('scroll:0')
            self.assertEqual(counts(), before[:5] + [2, 0])

    def test_live_script_and_ordinary_pixel_parity(self):
        with self.agent('--size', '390x680') as ask:
            state = ask()
            state = ask('click ' + ref(state, 'Interactive notebook'))
            state = ask('fill ' + ref(state, 'species') + ' Robin')
            self.assertTrue(item(state, 'species')['focused'])
            old = ref(state, 'Count one')
            state = ask('click ' + old)
            self.assertIn('Robin: 1', state['text'])
            self.assertEqual(ask('click ' + old)['error'], 'stale_ref')
            ordinary = ['open:workshop.html', 'tab', 'tab', 'replace:Robin', 'tab', 'enter']
            for actions in ([], ['find:button'], ['select-all'], ['resize:325x220', 'scroll:170']):
                for action in actions:
                    state = ask(action)
                    ordinary.append(action)
                if 'find:button' in actions:
                    self.assertEqual((state['match'], state['matches']), (1, 1))
                if 'select-all' in actions:
                    self.assertIn('Robin: 1', ask('selection')['selection'])
                first = ask('screenshot')
                self.assertEqual(first['revision'], state['revision'])
                self.assertEqual(first['pixels'], self.pixels(ordinary))
                self.assertEqual(ask('screenshot'), first)
                self.assertEqual(ask('observe ' + str(state['offset'])), state)
            state = ask('observe')
            self.assertIn('Robin: 2', ask('click ' + ref(state, 'Count one'))['text'])

    def test_checked_choices_labels_and_get(self):
        with self.agent(mode='--headless') as ask:
            state = ask('click ' + ref(ask(), 'Make a sighting card'))
            field = item(state, 'Bird name')
            self.assertEqual((field['role'], field['value']), ('textbox', 'Bluebird'))
            self.assertTrue(field['required'] and field['editable'])
            state = ask('fill ' + field['ref'] + ' ')
            state = ask('click ' + ref(state, 'Make card'))
            self.assertIn('required', state['status'])
            state = ask('fill ' + ref(state, 'Bird name') + ' Red Kite')
            self.assertTrue(item(state, 'Garden')['checked'])
            state = ask('click ' + ref(state, 'Woodland'))
            self.assertFalse(item(state, 'Garden')['checked'])
            self.assertTrue(item(state, 'Woodland')['checked'])
            state = ask('click ' + ref(state, 'Seen in flight'))
            self.assertTrue(item(state, 'Seen in flight')['checked'])
            state = ask('click ' + ref(state, 'Preview'))
            self.assertIn('Red Kite / Woodland / In flight', state['text'])
            state = ask('click ' + ref(state, 'Make card'))
            self.assertEqual(state['url'], '/card.html?bird=Red+Kite&habitat=Woodland&flight=In+flight')
            self.assertTrue(state['back'])
            self.assertEqual(item(ask('back'), 'Bird name')['value'], 'Bluebird')

    def test_stale_across_identical_documents_and_failed_follow(self):
        html = '<a href="other.html">Next</a><input id=note><a href="missing.html">Missing</a>'
        self.start.write_text(html)
        (self.work / 'other.html').write_text(html)
        with self.agent(self.start) as ask:
            before = ask()
            old = ref(before, 'note')
            after = ask('click ' + ref(before, 'Next'))
            self.assertEqual(after['url'], '/other.html')
            self.assertEqual(old.split(':')[1], ref(after, 'note').split(':')[1])
            self.assertEqual(ask('fill ' + old + ' wrong')['error'], 'stale_ref')
            state = ask('back')
            self.assertTrue(state['forward'])
            failed = ask('open:missing.html')
            self.assertEqual(failed['error'], 'navigation_failed')
            self.assertEqual(failed['revision'], state['revision'])
            failed = ask('click ' + ref(state, 'Missing'))
            self.assertFalse(failed['ok'])
            self.assertTrue(failed['forward'])
            self.assertTrue(item(failed, 'Missing')['focused'])
            self.assertEqual(ask('focus ' + ref(state, 'note'))['error'], 'stale_ref')
            self.assertEqual(ask('forward')['url'], '/other.html')
            before = ask('observe')
            ask('reload')
            self.assertEqual(ask('click ' + ref(before, 'Next'))['error'], 'stale_ref')

    def test_no_markup_or_unsupported_fields_and_safe_errors(self):
        self.start.write_text('''<title>Say &quot;Hi&quot;</title><p>☁ café</p><script>let unseen = 7;</script>
            <p style="display:none"><button>invisible</button></p>
            <input type=password value=private><input type=hidden value=private>
            <button disabled>Disabled</button><a href="#end">Go <b>there</b></a>
            <label for=r>Read <b>only</b></label><input id=r readonly value=sample>
            <input aria-label="Answer" placeholder="Hint"><form method=post><button>Post</button></form>
            <p id=end>End</p>''')
        with self.agent(self.start) as ask:
            state = ask()
            self.assertEqual(state['title'], 'Say "Hi"')
            self.assertIn('☁ café', state['text'])
            for excluded in ('unseen', 'invisible', 'private', 'script'):
                self.assertNotIn(excluded, str(state))
            self.assertNotIn('ref', item(state, 'Disabled'))
            self.assertFalse(item(state, 'Read only')['editable'])
            for label in ('Read only', 'Go there', 'Post'):
                self.assertEqual(ask('fill ' + ref(state, label) + ' no')['error'], 'action_not_allowed')
            for invalid in [b'click 1:0\x00', b'fill 1:9 \xff', 'click 1:0', 'click 1:4294967296',
                            'click 1:42x', 'observe -1', 'observe 99999', 'resize:888x0', 'dump',
                            'screenshot no.png', 'fill ' + ref(state, 'Answer') + ' ' + 'a' * 4096]:
                self.assertFalse(ask(invalid)['ok'])
            self.assertEqual(ask('observe'), state)
            value = '  café ☁ "x" \\  '
            state = ask('fill ' + ref(state, 'Answer') + ' ' + value)
            self.assertEqual(item(state, 'Answer')['value'], value)
            state = ask('click ' + ref(state, 'Post'))
            self.assertIn('Only simple GET', state['status'])
            self.assertEqual(ask('click ' + ref(state, 'Go there'))['url'], '/index.html#end')

    def test_bounded_pages_can_act_offscreen_without_scroll_or_replay(self):
        self.start.write_text('<p>' + 'abcdefghijk ' * 1100 + 'tail</p>' + ''.join(
            f'<p><input placeholder="field{i}"></p>' for i in range(73)))
        with self.agent(self.start, '--size', '300x180') as ask:
            state = ask()
            controls, text = [], []
            self.assertIsNotNone(state['next'])
            while True:
                self.assertEqual((state['revision'], state['scroll']), (1, 0))
                self.assertLessEqual(len(state['controls']), 24)
                self.assertLess(len(state['text'].encode()), 8192)
                controls.extend(state['controls'])
                text.append(state['text'])
                if state['next'] is None:
                    break
                offset = state['next']
                self.assertGreater(offset, state['offset'])
                state = ask(f'observe {offset}')
            self.assertEqual(' '.join(text).count('abcdefghijk'), 1100)
            self.assertIn('tail', ' '.join(text))
            self.assertEqual([c['label'] for c in controls], [f'field{i}' for i in range(73)])
            self.assertEqual(ask('observe')['scroll'], 0)
            state = ask('focus ' + controls[-1]['ref'])
            self.assertGreater(state['scroll'], 0)
            self.assertTrue(item(state, 'field72')['focused'])
            self.assertEqual(ask('click ' + controls[0]['ref'])['error'], 'stale_ref')
            self.assertEqual(ask('click 2:' + controls[0]['ref'].split(':')[1])['error'], 'unknown_ref')

    def test_mobile_negotiation_keeps_bundle_and_size_limits(self):
        with self.agent(mode='--mobile') as ask:
            state = ask('agent:390x680')
            self.assertEqual((state['width'], state['height']), (390, 680))
            for bad in ('open:/extra.html', 'open:file:///private.html', 'resize:1025x300',
                        'open:https://user@reader.test/', 'agent:320x300', 'start:320x300'):
                self.assertFalse(ask(bad)['ok'])
            state = ask('click ' + ref(state, 'Interactive notebook'))
            self.assertEqual(state['url'], '/workshop.html')
            self.assertEqual(ask('screenshot')['revision'], state['revision'])
        for mode, args, data, rc in [('--agent', ['--dump'], b'', 2), ('--agent', ['--action', 'tab'], b'', 2),
                                     ('--mobile', [], b'agent:1025x300\n', 1),
                                     ('--mobile', [], b'agent:360x300 extra.html\n', 1),
                                     ('--agent', [], b'X' * 4200, 1), ('--agent', [], b'observe', 1)]:
            result = subprocess.run([BROWSER, mode, *args], input=data, capture_output=True, timeout=5)
            self.assertEqual(result.returncode, rc)


if __name__ == '__main__':
    unittest.main()
