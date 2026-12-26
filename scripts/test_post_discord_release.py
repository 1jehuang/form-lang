"""Offline tests. No real tokens, GitHub mutations or Discord requests."""
import contextlib
import io
import json
import os
import unittest
from unittest.mock import patch

from scripts import post_discord_release as bot

TAG = 'v0.7.0'
MID = '1234567890123456789'
HOOK = 'https://discord.com/api/webhooks/' + MID + '/' + 'fake_' * 12
BODY = ('Form 0.7.0 lets you inspect the implementation and the work it incurs together. '
        'More details.\r\n\r\n### Install\r\nDownload the kit.')


class Delivery(unittest.TestCase):
    def setUp(self):
        self.release = dict(tag_name=TAG, id=42, html_url=bot.release_url(TAG), draft=False,
                            prerelease=False, body=BODY, published_at='2026-12-01',
                            assets=[dict(name='form-0.7.0-linux-x86_64.tar.gz', state='uploaded', size=1)])
        self.event = dict(repository=dict(full_name=bot.REPO, fork=False, private=False,
                                          default_branch='master'), inputs=dict(tag=TAG))
        self.enterContext(patch.dict(os.environ, dict(GITHUB_EVENT_PATH='fake', GH_TOKEN='test-token',
            DISCORD_RELEASE_WEBHOOK=HOOK, GITHUB_REPOSITORY=bot.REPO, GITHUB_REF='refs/heads/master',
            GITHUB_EVENT_NAME='workflow_dispatch'), clear=True))
        self.enterContext(patch.object(bot.Path, 'read_text', side_effect=lambda: json.dumps(self.event)))
        self.api = self.enterContext(patch.object(bot, 'request', side_effect=self.request))
        self.posts = []
        self.failure = ''

    def request(self, host, method, path, payload=None, token=None):
        if host == 'discord.com':
            self.assertEqual((method, path, token), ('POST', HOOK[len('https://discord.com'):] + '?wait=true', None))
            self.assertIn('form-discord-pending:v0.7.0:', self.release['body'])
            self.posts.append(payload)
            if self.failure == 'timeout':
                raise TimeoutError(HOOK + 'test-token')
            if self.failure == 'edit':
                self.release['body'] += '\nExternal edit'
            return {'id': 'bad' if self.failure == 'receipt' else MID}
        self.assertEqual(host, 'api.github.com')
        self.assertEqual(path, bot.BASE + ('/42' if token else '/tags/' + TAG))
        if method == 'PATCH':
            self.assertEqual(token, 'test-token')
            self.assertEqual(list(payload), ['body'])
            if self.failure == ('confirm' if self.posts else 'reserve'):
                raise TimeoutError('test-token')
            if self.failure != 'lost':
                self.release.update(payload)
            return dict(self.release, **payload)
        self.assertEqual(method, 'GET')
        return self.release.copy()

    def cli(self, *args, status=1):
        output = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            self.assertEqual(bot.main(['--tag', TAG, *args]), status)
        self.assertNotIn('fake_', output.getvalue())
        self.assertNotIn('test-token', output.getvalue())
        return output.getvalue()

    def test_preview(self):
        os.environ.clear()
        for args in [[], ['--dry-run']]:
            self.api.reset_mock()
            text = self.cli(*args, status=0)
            self.api.assert_called_once_with('api.github.com', 'GET', bot.BASE + '/tags/' + TAG, token=None)
            for phrase in ['experimental systems language for code and proofs', 'inspect the implementation',
                           './form --model FormLang/ResultSum.form', 'https://jcode.sh/form-lang/updates',
                           bot.release_url(TAG)]:
                self.assertIn(phrase, text)
            self.assertNotRegex(text, 'Install|More details|Download|[—–]| - ')

    def test_next_release(self):
        text = bot.message('v1.2.3', 'New proofs. Try one! Third.\n\n### Installation')['content']
        self.assertIn('New proofs. Try one!', text)
        self.assertNotRegex(text, 'Third|Installation|ResultSum')

    def test_publish_then_manual_replay(self):
        self.event.update(action='published', release=self.release.copy())
        with patch.dict(os.environ, GITHUB_EVENT_NAME='release', GITHUB_REF='refs/tags/' + TAG):
            bot.run(TAG, True)
        self.assertEqual(self.release['body'], BODY + '\n\n<!-- form-discord-announced:v0.7.0 -->\n'
                         f'<!-- form-discord-message:v0.7.0:{MID} -->')
        self.assertIn('Already announced', self.cli('--send', status=0))
        payload, = self.posts
        self.assertEqual(payload['allowed_mentions'], {'parse': []})
        self.assertEqual(payload['username'], 'Form')
        self.assertEqual(payload['content'], self.cli('--dry-run', status=0).strip())

    def test_bad_context_or_tag(self):
        for tag in ['v0.1.2-rc1', '0.7.0', 'v01.2.3', 'v1.2.3/..']:
            with self.assertRaises(bot.Stop):
                bot.run(tag, False)
        for env in [dict(GITHUB_REPOSITORY='fork/form-lang'), dict(GITHUB_REF='refs/heads/topic'),
                    dict(GITHUB_EVENT_NAME='push')]:
            with patch.dict(os.environ, env):
                self.cli('--send')
        for repo in [dict(private=True), dict(fork=True), dict(default_branch='other')]:
            with patch.dict(self.event['repository'], repo):
                self.cli('--send')
        self.api.assert_not_called()

    def test_rejections_before_write(self):
        for change in [dict(draft=True), dict(prerelease=True), dict(published_at=None),
                       dict(tag_name='v1.0.0'), dict(html_url='other'), dict(assets=[]),
                       dict(assets=[dict(self.release['assets'][0], name='form-0.6.0-linux-x86_64.tar.gz')])]:
            with patch.dict(self.release, change):
                self.cli('--send')
        for body in ['@everyone', 'https://example.org', '### Installation', 'Download now',
                     'New.\n<!-- form-discord-announced:v0.7.0 -->', 'New.\n<!-- form-discord-message:bad -->']:
            with patch.dict(self.release, body=body):
                self.cli('--send')
        for hook in ['', HOOK + '?wait=false', HOOK + '#x', HOOK.replace('https:', 'http:'),
                     HOOK.replace('.com', '.com.evil'), HOOK.replace('.com', '.com@evil')]:
            with patch.dict(os.environ, DISCORD_RELEASE_WEBHOOK=hook):
                self.cli('--send')
        self.assertTrue(all(c.args[1] == 'GET' for c in self.api.call_args_list))

    def test_failed_reservation(self):
        for self.failure in ['reserve', 'lost']:
            self.cli('--send')
        self.assertFalse(self.posts)

    def test_uncertain_delivery_never_reposts(self):
        for self.failure in ['timeout', 'receipt', 'edit', 'confirm']:
            with self.subTest(self.failure):
                self.release['body'] = BODY
                self.posts.clear()
                self.cli('--send')
                self.assertIn('pending:', self.release['body'])
                self.assertIn('Reconcile', self.cli('--send'))
                self.assertEqual(len(self.posts), 1)
                if self.failure == 'edit':
                    self.assertTrue(self.release['body'].endswith('External edit'))


class Transport(unittest.TestCase):
    @patch.object(bot.http.client, 'HTTPSConnection')
    def test_never_redirect_or_retry(self, connection):
        for status in [302, 429, 500]:
            connection.reset_mock()
            connection.return_value.getresponse.return_value.status = status
            with self.assertRaises(bot.Stop):
                bot.request('discord.com', 'POST', '/fake')
            connection.assert_called_once()
            connection.return_value.request.assert_called_once()
