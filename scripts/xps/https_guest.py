"""GET one public HTTPS root with stock curl inside a fresh Form KVM guest."""
from ipaddress import IPv4Address, IPv4Network
import json
from pathlib import Path
import re
import subprocess
import sys
import time


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
CA = '/etc/ssl/certs/ca-certificates.crt'
LIMIT = 64 * 1024
LABEL = re.compile(r'[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?')
NONPUBLIC = {'alt', 'arpa', 'corp', 'example', 'home', 'internal', 'invalid',
             'lan', 'local', 'localdomain', 'localhost', 'onion', 'test'}


class Refused(Exception):
    """Only fixed diagnostics, never resolver or guest text."""


def hostname(url):
    # A deliberately smaller language than either a URL parser or curl's CLI.
    match = re.fullmatch(r'https://([a-z0-9.-]{1,253})/?', url)
    if match:
        host = match[1]
        labels = host.split('.')
        if (len(labels) >= 2 and re.fullmatch('[a-z]{2,63}', labels[-1])
                and labels[-1] not in NONPUBLIC
                and all(LABEL.fullmatch(s) and not s.startswith('xn--') for s in labels)):
            return host
    raise Refused('expected https://public.dns.name/ with no port, path or credentials')


def run(argv, timeout, *, cancel=None):
    options = dict(cwd='/', env={'PATH': '/usr/bin:/bin', 'LANG': 'C'},
                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if cancel is None:
        return subprocess.run(argv, timeout=timeout, **options)
    # The viewer can close during lookup, route checks or the KVM job. Keep
    # ownership in this worker: kill on cancellation/timeout, then reap on exit.
    if cancel.is_set():
        raise Refused('cancelled')
    with subprocess.Popen(argv, **options) as child:
        deadline = time.monotonic() + timeout
        try:
            while not cancel.is_set():
                left = deadline - time.monotonic()
                if left <= 0:
                    raise subprocess.TimeoutExpired(argv, timeout)
                try:
                    data, _ = child.communicate(timeout=min(.1, left))
                except subprocess.TimeoutExpired:
                    continue
                return subprocess.CompletedProcess(argv, child.returncode, data)
            raise Refused('cancelled')
        finally:
            if child.poll() is None:
                child.kill()


def resolve(host, *, cancel=None):
    # Absolute name: no search suffixes. Resolve once, reject *all* mixed sets.
    result = run(['/usr/bin/getent', 'ahostsv4', host + '.'], 6, cancel=cancel)
    if result.returncode or not result.stdout:
        raise Refused('host IPv4 lookup failed')
    addresses = []
    for line in result.stdout.splitlines():
        ip = IPv4Address(line.partition(b' ')[0].decode('ascii'))
        if (not ip.is_global or ip.is_multicast or ip.is_reserved
                or ip in IPv4Network('192.0.0.0/24') or ip in IPv4Network('192.88.99.0/24')):
            raise Refused('not a public IPv4 destination')
        addresses.append(ip)
    return addresses[0]


def wlan_route(ip, *, cancel=None):
    # Reject local/on-link delivery even for a globally numbered address.
    result = run(['/usr/bin/ip', '-j', '-4', 'route', 'get', str(ip),
                  'ipproto', 'tcp', 'dport', '443'], 2, cancel=cancel)
    if result.returncode:
        raise Refused('no route to public destination')
    route, = json.loads(result.stdout)
    if (route.get('type', 'unicast') != 'unicast' or not route.get('dev')
            or route['dev'] == 'lo' or 'gateway' not in route):
        raise Refused('expected a routed, off-link destination')
    return route['dev'] == 'wlan0'


def command(host, ip):
    return [KERNEL, '--kvm', '--cpus', '1', '--tasks', '1', '--memory', '256',
            '--wall-ms', '16000', '--output-bytes', str(LIMIT + 128),
            '--allow-tcp', f'{ip}:443', '--file', CA, CA,
            '--', '/usr/bin/curl', '-q', '--silent', '--fail', '--globoff',
            '--proto', '=https', '--http1.1', '--ipv4', '--noproxy', '*', '--proxy', '',
            '--no-location', '--max-redirs', '0', '--no-insecure', '--tlsv1.2',
            '--cacert', CA, '--resolve', f'{host}:443:{ip}', '--connect-timeout', '5',
            '--max-time', '12', '--max-filesize', str(LIMIT), '--write-out',
            '\n%{response_code} %{ssl_verify_result} %{num_redirects} %{remote_ip} %{remote_port} %{size_download}',
            '--url', f'https://{host}/']


def response(result, ip):
    if result.returncode == 60:
        raise Refused('guest curl rejected the TLS certificate')
    if result.returncode:
        raise Refused(f'guest job failed (status {result.returncode})')
    # Only the last line comes from curl's write-out. Never display partial data.
    body, separator, report = result.stdout.rpartition(b'\n')
    if (not separator or len(body) > LIMIT or not re.fullmatch(rb'2[0-9]{2}', report[:3])
            or report[3:] != f' 0 0 {ip} 443 {len(body)}'.encode('ascii')):
        raise Refused('expected a verified, complete 2xx response from the pinned peer')
    return int(report[:3]), body


def display(body):
    return ''.join(chr(c) if c == 10 or 32 <= c <= 126 else f'\\x{c:02x}' for c in body)


def fetch(url, *, cancel=None):
    host = hostname(url)
    ip = resolve(host, cancel=cancel)
    before = wlan_route(ip, cancel=cancel)
    result = run(command(host, ip), 20, cancel=cancel)
    after = wlan_route(ip, cancel=cancel)
    code, body = response(result, ip)
    return code, body, before and after


def main(args):
    if len(args) != 1 or args == ['--help']:
        print('usage: python3 -IS scripts/xps/https_guest.py https://example.com/', file=sys.stderr)
        return 0 if args == ['--help'] else 2
    try:
        code, body, wlan = fetch(args[0])
    except Refused as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, ValueError, subprocess.TimeoutExpired):
        print('lookup, route check or KVM launch failed or timed out', file=sys.stderr)
        return 1
    route = ', host route wlan0 before and after' if wlan else ''
    print(f'Form guest curl: HTTP {code}, TLS verified, {len(body)} bytes{route}', file=sys.stderr)
    print(display(body))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
