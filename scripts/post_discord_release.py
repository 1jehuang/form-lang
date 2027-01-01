"""Preview or check a public Form release, or deliver from the serialized workflow."""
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
TAG = rf'(?:kernel-)?v{VERSION}\.{VERSION}\.{VERSION}'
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
    if not (r.get('tag_name') == tag and r.get('html_url') == release_url(tag)
            and r.get('draft') is False and r.get('prerelease') is False
            and r.get('published_at') and type(r.get('id')) is int and r['id'] > 0
            and (expected_id is None or r['id'] == expected_id)
            and isinstance(r.get('body'), str)):
        raise Stop('Not the expected public stable release.')
    # Kernel releases describe the tagged source, never a compiler download.
    if not tag.startswith('kernel-v'):
        kit = f'form-{tag[1:]}-linux-x86_64.tar.gz'
        if not any(a.get('name') == kit and a.get('state') == 'uploaded'
                   and a.get('size', 0) > 0 for a in r.get('assets', [])):
            raise Stop('Missing the expected public Form kit.')
    return r


def reviewed(text):
    if (not text or len(text) > 340 or text.count('`') % 2
            or re.search(r'[@<>\[\]#]|://|\w+\.[a-z]{2,}\b|```|[—–]|\s-+\s|'
                         r'^(?:[-*]|install|download|sha256|curl|wget|tar )|[\x00-\x1f]',
                         text, re.I)):
        raise Stop('Review the release description before announcing.')
    return text


def description(tag, body):
    # Only the opening block can be shared. Never scan later install instructions,
    # examples, or delivery comments for plausible-looking highlights.
    body = body.strip().replace('\r\n', '\n')
    if body.startswith('### Highlights\n'):
        block = re.split(r'\n\s*\n', body.split('\n', 1)[1].lstrip(), maxsplit=1)[0]
        lines = block.splitlines()
        if not 1 <= len(lines) <= 4 or not all(line.startswith('- ') for line in lines):
            raise Stop('Expected one to four short highlight bullets.')
        return '\n'.join('- ' + reviewed(line[2:].strip()) for line in lines)
    paragraph = re.split(r'\n\s*\n|\n(?=[#>*-]|```|<!--)', body, maxsplit=1)[0]
    sentences = re.split(r'(?<=[.!?])\s+', ' '.join(paragraph.split()))
    return reviewed(' '.join(sentences[:1 if tag == 'v0.7.0' else 2]))


def message(tag, body):
    opening = description(tag, body)
    title = f'**Form {tag[1:]} is here!**'
    if tag.startswith('kernel-v'):
        title = f'**Form Kernel {tag.removeprefix("kernel-v")}** (source release)'
    elif tag == 'v0.7.0':
        title = '**Meet Form**, an experimental systems language for code and proofs.'
        opening += ('\n\nTry `./form --model FormLang/ResultSum.form` to see one '
                    'instruction and the four words that encode it.\n\n'
                    'In the full source checkout, **Form Kernel** checks its work report '
                    'against the linked machine code.')
    content = (f'{title}\n\n{opening}\n\n[Form updates](https://jcode.sh/form-lang/updates#{tag})'
               f' · [Release {tag}]({release_url(tag)})')
    if len(content.encode('utf-16-le')) > 2 * 2000:
        raise Stop('Shorten the release highlights before announcing.')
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
                and event['inputs'].get('send') == 'true'
                and event['inputs']['tag'] == tag):
            return None
        if (os.getenv('GITHUB_EVENT_NAME') == 'release' and event['action'] == 'published'
                and os.getenv('GITHUB_REF') == 'refs/tags/' + tag):
            r = event['release']
            if (r['draft'] is False and r['prerelease'] is False and r['tag_name'] == tag
                    and type(r['id']) is int):
                return r['id']
    raise Stop('Unexpected workflow context.')


def mark(tag, rid, body, token):
    result = request('api.github.com', 'PATCH', f'{BASE}/{rid}', {'body': body}, token)
    if result.get('id') != rid or result.get('body') != body or fetch(tag, rid, token)['body'] != body:
        raise Stop('Could not verify marker. Inspect release before retrying.')


def receipt_id(body, confirmed, receipt):
    if PREFIX not in body.lower():
        return None
    match = re.search(re.escape(confirmed) + r'\s+' + re.escape(receipt) + f'({ID}) -->', body)
    if body.lower().count(PREFIX) != 2 or not match:
        raise Stop('Pending or inconsistent markers. Reconcile manually.')
    return match[1]


def run(tag, send, *, check_receipt=False):
    if not re.fullmatch(TAG, tag) or len(tag) > 64:
        raise Stop('Expected a stable vX.Y.Z or kernel-vX.Y.Z tag.')
    release = fetch(tag, trusted_event(tag) if send else None)
    body, rid = release['body'], release['id']
    if not send and not check_receipt:
        print(message(tag, body)['content'])
        return
    confirmed = f'<!-- {PREFIX}announced:{tag} -->'
    receipt = f'<!-- {PREFIX}message:{tag}:'
    mid = receipt_id(body, confirmed, receipt)
    if check_receipt:
        if not mid:
            raise Stop('No Discord receipt recorded. Check the workflow and channel before retrying.')
        print(f'{tag} Discord message ID: {mid}')
        return
    if mid:
        print('Already announced.')
        return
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
    mode.add_argument('--check-receipt', action='store_true', help='read the recorded Discord message ID without posting')
    args = parser.parse_args(argv)
    try:
        run(args.tag, args.send, check_receipt=args.check_receipt)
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
