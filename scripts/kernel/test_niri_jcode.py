"""Exercise packaged Jcode via Foot in disposable Form KVM Niri, never host X11."""
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import secrets
import string
import tempfile
import time
import unittest

from PIL import Image

import niri_desktop as live


# niri_desktop.viewer sends XKB US hardware keycodes (evdev + 8).
US = {c: start + i for start, row in ((10, '1234567890-='), (24, 'qwertyuiop[]'),
                                     (38, "asdfghjkl;'"), (52, 'zxcvbnm,./'),
                                     (51, '\\'), (65, ' ')) for i, c in enumerate(row)}
SHIFT = dict(zip('!@#$%^&*()_+{}:"<>?|', "1234567890-=[];',./\\", strict=True))
TAB, RETURN, LSHIFT, ALT, LEFT, RIGHT = 23, 36, 50, 64, 113, 114
ATLAS = string.ascii_letters + string.digits + '/='
COMMAND = '/usr/bin/jcode --no-update --no-selfdev --onboarding-sim'
# The dedicated welcome layout hides the transient status notice. Check the
# visible body instead. Only the simulator supplies this three-provider set
# to the empty guest home. Never submit a login or import a provider.
CARDS = {
    1: ('Log in to OpenAI', 'Yes', 'No'),
    2: ('We found 3 existing logins', 'Import less', 'GitHub Copilot'),
    3: ('Continue', 'OpenAI/Codex', 'GitHub Copilot', 'Yes', 'No'),
}


@lru_cache(maxsize=2048)
def ink(cell):
    """Binary mask relative to cell background, ignoring text color and polarity."""
    lo, hi = min(cell), max(cell)
    if hi - lo < 6:
        return 0
    threshold = (lo + hi + 1) // 2
    bg = int(cell[0] >= threshold)
    table = bytes([bg]) * threshold + bytes([1 - bg]) * (256 - threshold)
    return int.from_bytes(cell.translate(table), 'little')


def lines(screen):
    # Stock 900x1105 Foot, Liberation Mono 11, no padding, under the 20px bar.
    grey = screen.crop((0, 20, 900, 1125)).convert('L')
    for y in range(0, 61 * 18, 18):
        yield [ink(grey.crop((x, y, x + 9, y + 18)).tobytes()) for x in range(0, 900, 9)]


def decoder(screen):
    rows = lines(screen)
    glyphs = {0: ' '}
    for _ in range(2):  # Normal and bold, calibrated in this same Foot.
        for mask, char in zip(next(rows), ATLAS):
            if glyphs.setdefault(mask, char) != char:
                raise RuntimeError('ambiguous glyph or unexpected Foot font/geometry')

    @lru_cache(maxsize=2048)
    def match(mask):
        if mask in glyphs:
            return glyphs[mask]
        # Allow only a few antialiasing pixels to cross the threshold.
        distance, char = min(((mask ^ g).bit_count(), c) for g, c in glyphs.items())
        return char if distance <= 4 else '?'

    return lambda shot: '\n'.join(''.join(map(match, row)) for row in lines(shot))


def exercise(desktop, launcher=None, *, note=None, reopen=False, replay=False):
    def pump():
        result = desktop.pump()
        if result is not None:
            raise RuntimeError(f'unexpected desktop exit {result}')

    def key(*codes):
        for code in codes:
            desktop.send(1, code)
        for code in reversed(codes):
            desktop.send(2, code)
        pump()
        time.sleep(.008)

    def shell(command):
        for c in command:
            if c.isupper() or c in SHIFT:
                key(LSHIFT, US[SHIFT.get(c, c.lower())])
            else:
                key(US[c])
        key(RETURN)

    def wait(label, condition, timeout=45):
        deadline = time.monotonic() + timeout
        last = 0
        while time.monotonic() < deadline:
            pump()
            if desktop.screen.frames > last:
                last = desktop.screen.frames
                shot = Image.frombytes('RGB', (live.WIDTH, live.HEIGHT),
                                       bytes(desktop.screen.pixels), 'raw', 'BGRX')
                if condition(shot):
                    print('OK', label, flush=True)
                    return shot
            time.sleep(.01)
        raise TimeoutError('no visible response: ' + label)

    def marker(rgb):
        return r'\e[48;2;%sm            \e[m' % ';'.join(map(str, rgb))

    def visible(shot, rgb):
        return shot.crop((0, 20, 148, live.HEIGHT)).tobytes().count(rgb) > 1000

    # Same boot and executed-command signals as LiveDesktop.exercise, using
    # Desktop.send and Screen directly. Never open a host display or home.
    cyan = (137, 220, 235)
    wait('Waybar and Foot', lambda s: s.getpixel((900, 19)) == s.getpixel((900, 300)) == cyan
         and s.crop((0, 20, 800, 115)).tobytes().count(bytes.fromhex('cdd6f4')) > 350)
    ready, returned = (bytes((red, *secrets.token_bytes(2))) for red in (93, 171))
    clear = r'\e[2J\e[H'
    storage = '! -e /persist' if note is None else '$PWD == /persist && -x /usr/bin/save'
    shell(f'[[ $HOME == /tmp/home && {storage} && -t 0 && -t 1 && '
          '$JCODE_NO_TELEMETRY == 1 && $JCODE_NO_UPDATE == 1 && $JCODE_THEME == dark ]] && '
          f"printf '{clear}{ATLAS}\\n\\e[1m{ATLAS}\\e[m\\n{marker(ready)}\\n'")
    initial = wait('disposable offline shell and glyphs', lambda s: visible(s, ready))
    decode = decoder(initial)
    if replay:
        # The existing /srv loopback fixture, not a model, requests one bash
        # tool call. It sends DONE only after seeing the compiler, executable
        # and status markers. Run the resulting guest executable independently.
        prompt = 'Build the local Form probe for Orbit' + secrets.token_hex(5)
        shell('cd /tmp && export LMSTUDIO_BASE_URL=http://127.0.0.1:1234/v1 '
              'LMSTUDIO_API_BASE=http://127.0.0.1:1234/v1')
        shell('extra=; [[ $(jcode run --help) == *--no-serverless* ]] && extra=--no-serverless')
        shell('/srv | (read -r start && [[ $start == READY ]] && '
              'jcode run --no-update $extra --provider lmstudio -m local --tools bash --json '
              f"'{prompt}' </dev/null >/dev/null && "
              'read -r end && [[ $end == DONE ]] && ./unit)')
        wait('Jcode tool built a runnable guest program', lambda s: 'FORM PROBE PASS' in decode(s))

        # Playback can finish before the last streamed text is painted. Check
        # the complete answer in the export. Clear the screen between checks:
        # neither the shell echo nor the export can supply the tool intent.
        player = 'jcode replay --no-selfdev --no-update'
        session = '$HOME/.jcode/sessions/*.json'
        shell(f"printf '{clear}'; {player} --export {session} | grep '\"text\"'")

        def recorded(shot):
            text = decode(shot)
            return prompt in text and 'FORM GUEST' in text

        wait('Jcode recorded the prompt and reply', recorded)
        shell(f"printf '{clear}'; {player} {session}; printf '{marker(returned)} status=%d\\n' $?")

        def transcript(shot):
            if visible(shot, returned):
                raise RuntimeError('Jcode replay exited before interaction')
            text = decode(shot)
            return prompt in text and 'Compile and execute' in text and 'bash' in text.lower()

        wait('Jcode replay of the new tool turn', transcript)
        key(US['q'])
        wait('Jcode replay quit to Foot', lambda s: visible(s, returned) and
             re.search(r'(?m) status=0 *$', decode(s)))
        return

    if note is not None:
        def shown(label, *parts):
            def check(shot):
                text = decode(shot)
                return all(part in text for part in parts)
            wait(label, check)

        if reopen:
            # No input document, saved HOME or echo of the nonce. Only the
            # workspace export can supply the random text on this boot.
            shell('[[ ! -e /tmp/in && -s project.json ]] && jcode memory stats')
            wait('fresh Jcode home', lambda s: re.search(
                r'(?m)^ *Global memories. +0 *$', decode(s)))
            shell('jcode memory import --scope global project.json && jcode memory search Orbit')
            shown('Jcode found the saved note', 'Imported 1 memories',
                  'Found 1 memories matching', note)
        else:
            stamp = '2026-12-19T16:00:00Z'
            item = dict(id='foot', category='fact', scope='global', content=note,
                        tags=['offline'], access_count=0, created_at=stamp, updated_at=stamp)
            data = json.dumps([item], separators=(',', ':'))
            shell(f"echo '{data}' >/tmp/in && jcode memory import --scope global /tmp/in")
            shown('Jcode imported a local note', 'Imported 1 memories')
            shell('jcode memory export project.json && save')
            shown('Jcode export and workspace checkpoint', 'Exported 1 memories', 'Saved /persist')
        return

    if launcher:
        # The centered Foot underline already covers x=950. Its exclusive
        # right edge becomes the center of the second tab as the pair centers.
        middle = live.WIDTH // 2
        tab_x = next((x for x in range(middle, live.WIDTH)
                      if initial.getpixel((x, 19)) != cyan), None)
        if tab_x is None or tab_x == middle:
            raise RuntimeError('missing initial Foot tab boundary')

        # These launch the ordinary application, not the onboarding simulator.
        # Do not type into its sign-in prompt. Only the compositor closes it.
        if launcher == 'waybar':
            # Center of Jcode, immediately left of Help on the fixed 20px bar.
            for kind, button in ((3, 0), (4, 1), (5, 1)):
                desktop.send(kind, button, live.WIDTH - 79, 10)
        else:
            key(ALT, US['j'])

        body = (920, 44, 1775, 1090)
        expected = ('Welcome to jcode', *CARDS[1])
        observed = set()

        def launched(shot):
            right = decode(shot.crop((middle, 0, live.WIDTH, live.HEIGHT)))
            # A late OSC 11 reply appeared in the composer. The colon is
            # not in the calibration alphabet, so match either rendering.
            if re.search(r'rgb[:?]0000/', right):
                raise AssertionError('terminal background reply appeared as Jcode input')
            shell_ready = visible(shot, ready)
            tab = shot.getpixel((tab_x, 19)) == cyan
            pane = shot.crop(body).getbbox() is not None
            labels = tuple(s for s in expected if s in right)
            # The generic suggestion screen can contain "No" in its banner.
            # Require both choices on the same line of the active card.
            buttons = re.search(r'\bYes\b.*\bNo\b', right) is not None
            generic = 'Log in to get started' in right
            observed.add(f'{shell_ready=}, {tab=}, {pane=}, {labels=}, {buttons=}, {generic=}')
            return shell_ready and tab and pane and labels == expected and buttons

        try:
            wait(launcher + ': ordinary Jcode tab', launched)
        except TimeoutError as error:
            raise TimeoutError(f'{error}. Observed frames: {sorted(observed)}') from None
        key(ALT, US['q'])
        wait('original Foot focused', lambda s: visible(s, ready) and
             s.getpixel((middle, 19)) == s.getpixel((middle, 300)) == cyan and
             s.getpixel((tab_x, 19)) != cyan and
             s.crop(body).getbbox() is None)
        return

    # No script(1), replacement program, extra PTY, server fixture, or TUI log.
    # The status marker is printed only after the actual foreground app exits.
    shell(f"printf '{clear}'; {COMMAND}; printf '{marker(returned)} status=%d\\n' \"$?\"")

    def step(n):
        seen = set()

        def painted(shot):
            text = decode(shot)
            if visible(shot, returned):
                status = re.search(r'status=(\d+)', text)
                code = status[1] if status else 'unknown'
                panic = ' reader source not set' if 'reader source not set' in text else ''
                raise RuntimeError(f'Jcode returned early: status={code}{panic}')
            # If the installed UI changes, diagnose only these fixed labels.
            # Never return raw terminal contents or read any application logs.
            for label in ('Starting server', 'Welcome to jcode', 'Telemetry settings',
                          *(s for card in CARDS.values() for s in card)):
                if label in text:
                    seen.add(label)
            pages = [page for page, card in CARDS.items() if all(s in text for s in card)]
            return pages == [n] and 'Welcome to jcode' in text

        try:
            wait(f'Onboarding card {n}: {CARDS[n][0]}', painted)
        except TimeoutError as error:
            raise TimeoutError(f'{error}. Observed labels: {sorted(seen)}') from None

    step(1)
    # Only simulator navigation, never Return or a prompt. Vary which neighbor
    # must replace page 2. Require all reversals, not just a moving cursor.
    # On card 2 the arrows move the highlight, not the page. Use the
    # arrows returning from cards 1 and 3, where they do change pages.
    choices = [((TAB,), 3, LEFT), ((LSHIFT, TAB), 1, RIGHT)]
    secrets.SystemRandom().shuffle(choices)
    for direction, target, back in choices:
        key(TAB)
        step(2)
        key(*direction)
        step(target)
        key(back)
        step(2)
        key(LSHIFT, TAB)
        step(1)


def shutdown(desktop):
    desktop.writer.close()  # Same clean desktop shutdown as LiveDesktop.test_input.
    deadline = time.monotonic() + 30
    while (result := desktop.pump()) is None:
        if time.monotonic() > deadline:
            raise TimeoutError('guest shutdown')
        time.sleep(.01)
    if result != 0:
        raise RuntimeError(f'desktop close status {result}')


class JcodeDesktop(unittest.TestCase):
    def run_guest(self, launcher=None, *, replay=False):
        if 0 in (os.getuid(), os.geteuid()):
            self.fail('run as an ordinary user')
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            image = live.stage(Path(tmp).resolve())
            with live.launch(image) as desktop:
                exercise(desktop, launcher, replay=replay)
                shutdown(desktop)

    def test_shortcut(self):
        self.run_guest('Alt+J')

    def test_waybar(self):
        self.run_guest('waybar')

    def test_navigation(self):
        self.run_guest()

    def test_tool_replay(self):
        self.run_guest(replay=True)

    def test_memory_workspace(self):
        if 0 in (os.getuid(), os.geteuid()):
            self.fail('run as an ordinary user')
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            volume = work / 'private'
            volume.mkdir(mode=0o700)
            image = live.stage(work, persistent=True)
            note = 'Orbit ' + secrets.token_hex(10)
            for reopen in (False, True):
                with live.launch(image, live.volume_dir(volume)) as desktop:
                    exercise(desktop, note=note, reopen=reopen)
                    shutdown(desktop)


if __name__ == '__main__':
    unittest.main()
