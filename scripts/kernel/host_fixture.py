"""Manifest-backed private launcher inputs for host tests."""
import hashlib
import subprocess

from raw_footprint import bank_key, stage_banks


def stage_host(directory):
    _, identity = stage_banks(directory)
    profile = directory / 'BanksProfile.form'
    if architecture(profile) != identity:
        raise ValueError('unexpected launcher identity')
    return profile


def architecture(profile):
    # Mutations repin one closure, so derive the v2 identity on each invocation.
    data = profile.read_bytes()
    names = [line.split()[1] for line in data.decode().splitlines() if line.startswith('module ')]
    return '2:' + hashlib.sha256(data).hexdigest() + ':' + bank_key() + ' ' + ' '.join(names)


def syscall_assembly(form, directory):
    """Link the checked launcher trampoline without its unrelated _start."""
    output = directory / 'RunHost.s'
    subprocess.run([form, '--assembly', '--architecture', architecture(directory / 'BanksProfile.form'),
                    'RunHost.form', output], cwd=directory, stdout=subprocess.DEVNULL, check=True)
    text = output.read_text()
    start = text.index('.globl fk_5_runSys\n')
    (directory / 'sys.s').write_text(text[start:text.index('\nret\n', start) + 5])
