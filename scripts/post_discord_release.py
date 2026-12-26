"""Preview a public Form kit announcement, or deliver from the serialized workflow."""
import argparse
import http.client
import json
import os
from pathlib import Path
import re
import secrets
import sys

REPO = '1jehuang/form-lang'
BASE = f'/repos/{REPO}/releases'
VERSION = r'(?:0|[1-9][0-9]*)'
TAG = rf'v{VERSION}\.{VERSION}\.{VERSION}'
ID = r'[1-9][0-9]{16,19}'
PREFIX = 'form-discord-'


class Stop(Exception):
    """Only constant, public diagnostics may reach the Actions log."""


def request(host, method, path, payload=None, token=None):
    # No redirects, proxy environment, automatic retries or echoed response bodies.
    conn = http.client.HTTPSConnection(host, timeout=20)
    headers = {'Cache-Control': 'no-cache', 'User-Agent': 'Form-release', 'Content-Type': 'application/json'}
    if token:
        headers['Authorization'] = 'Bearer ' + token
    try:
        conn.request(method, path, json.dumps(payload) if payload else None, headers)
        response = conn.getresponse()
        if response.status != 200:
            raise Stop('Remote request rejected. Check release markers before retrying.')
        result = json.load(response)
        if not isinstance(result, dict):
            raise Stop('Unexpected receipt. Check release markers.')
        return result
    finally:
        conn.close()


def release_url(tag):
    return f'https://github.com/{REPO}/releases/tag/{tag}'


def fetch(tag, expected_id=None, token=None):
    # Anonymous lookup also rejects releases visible only to the workflow token.
    path = f'{BASE}/{expected_id}' if token else f'{BASE}/tags/{tag}'
    r = request('api.github.com', 'GET', path, token=token)
    kit = f'form-{tag[1:]}-linux-x86_64.tar.gz'
    if not (r.get('tag_name') == tag and r.get('html_url') == release_url(tag)
            and r.get('draft') is False and r.get('prerelease') is False
            and r.get('published_at') and type(r.get('id')) is int and r['id'] > 0
            and (expected_id is None or r['id'] == expected_id)
            and isinstance(r.get('body'), str)
            and any(a.get('name') == kit and a.get('state') == 'uploaded'
                    and a.get('size', 0) > 0 for a in r.get('assets', []))):
        raise Stop('Not the expected public stable Form kit.')
    return r


def message(tag, body):
    # Use at most two opening sentences. Never fall through to the install section.
    paragraph = re.split(r'\n\s*\n|\n(?=[#>*-]|```|<!--)', body.strip(), maxsplit=1)[0]
    sentences = re.split(r'(?<=[.!?])\s+', ' '.join(paragraph.split()))
    opening = ' '.join(sentences[:1 if tag == 'v0.7.0' else 2])
    if (not opening or len(opening) > 340 or opening.count('`') % 2
            or re.search(r'[@<>\[\]#]|://|\w+\.[a-z]{2,}\b|```|[—–]|\s-+\s|'
                         r'^(?:[-*]|install|download|sha256|curl|wget|tar )|[\x00-\x1f]',
                         opening, re.I)):
        raise Stop('Review the opening description before announcing.')
    title = f'**Form {tag[1:]} is here!**'
    if tag == 'v0.7.0':
        title = '**Meet Form**, an experimental systems language for code and proofs.'
        opening += ('\n\nTry `./form --model FormLang/ResultSum.form` to see one '
                    'instruction and the four words that encode it.')
    content = (f'{title}\n\n{opening}\n\n[Form updates](https://jcode.sh/form-lang/updates)'
               f' · [Release {tag}]({release_url(tag)})')
    return {'content': content, 'username': 'Form', 'allowed_mentions': {'parse': []},
            'flags': 4}  # Suppress automatic link embeds.


def trusted_event(tag):
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    repo = event['repository']
    if (os.getenv('GITHUB_REPOSITORY') == repo['full_name'] == REPO
            and repo['fork'] is False and repo['private'] is False
            and repo['default_branch'] == 'master'):
        if (os.getenv('GITHUB_EVENT_NAME') == 'workflow_dispatch'
                and os.getenv('GITHUB_REF') == 'refs/heads/master'
                and event['inputs']['tag'] == tag):
            return None
        if os.getenv('GITHUB_EVENT_NAME') == 'release' and event['action'] == 'published':
            r = event['release']
            if (r['draft'] is False and r['prerelease'] is False and r['tag_name'] == tag
                    and type(r['id']) is int):
                return r['id']
    raise Stop('Unexpected workflow context.')


def mark(tag, rid, body, token):
    result = request('api.github.com', 'PATCH', f'{BASE}/{rid}', {'body': body}, token)
    if result.get('id') != rid or result.get('body') != body or fetch(tag, rid, token)['body'] != body:
        raise Stop('Could not verify marker. Inspect release before retrying.')


def run(tag, send):
    if not re.fullmatch(TAG, tag) or len(tag) > 64:
        raise Stop('Expected a stable vX.Y.Z tag.')
    release = fetch(tag, trusted_event(tag) if send else None)
    body, rid = release['body'], release['id']
    if not send:
        print(message(tag, body)['content'])
        return
    confirmed = f'<!-- {PREFIX}announced:{tag} -->'
    receipt = f'<!-- {PREFIX}message:{tag}:'
    if PREFIX in body.lower():
        if (body.lower().count(PREFIX) == 2 and
                re.search(re.escape(confirmed) + r'\s+' + re.escape(receipt) + ID + r' -->', body)):
            print('Already announced.')
            return
        raise Stop('Pending or inconsistent markers. Reconcile manually.')
    payload = message(tag, body)
    hook = re.fullmatch(rf'https://discord\.com(/api/webhooks/{ID}/[A-Za-z0-9_-]{{40,128}})',
                        os.getenv('DISCORD_RELEASE_WEBHOOK', ''))
    token = os.getenv('GH_TOKEN')
    if not hook or not token:
        raise Stop('Missing credentials or invalid webhook.')
    if fetch(tag, rid, token)['body'] != body:
        raise Stop('Release changed before delivery.')
    pending = body + f'\n\n<!-- {PREFIX}pending:{tag}:{secrets.token_hex(16)} -->'
    mark(tag, rid, pending, token)
    result = request('discord.com', 'POST', hook[1] + '?wait=true', payload)
    mid = result.get('id')
    if not isinstance(mid, str) or not re.fullmatch(ID, mid):
        raise Stop('Missing Discord message ID. Reconcile manually.')
    if fetch(tag, rid, token)['body'] != pending:
        raise Stop('Release changed during delivery. Reconcile manually.')
    mark(tag, rid, body + f'\n\n{confirmed}\n{receipt}{mid} -->', token)
    print('Announcement confirmed.')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--tag', required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--send', action='store_true')
    mode.add_argument('--dry-run', action='store_true', help='preview only (default)')
    args = parser.parse_args(argv)
    try:
        run(args.tag, args.send)
    except Stop as exc:
        print(exc, file=sys.stderr)
        return 1
    except Exception:
        # HTTP errors and parsing exceptions can contain credentials or release text.
        print('Announcement failed. Inspect release markers before retrying.', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
