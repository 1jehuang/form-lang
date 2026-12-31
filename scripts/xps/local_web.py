"""A single-file HTTP preview inside the offline Arch RAM guest. No boot service."""
from pathlib import Path

if __package__:
    from . import arch_userspace
else:
    import arch_userspace


# Guest script only. Select a basename once, never from a request. Reopen it
# on each GET so even a rename-on-save edit is visible in a second terminal.
_SOURCE = Path(__file__).with_name('preview')
PREVIEW = (_SOURCE / 'serve.tcl').read_bytes()


def files() -> dict[str, bytes]:
    """Use unmodified public ELFs and Tcl builtins only, not host startup files."""
    result = arch_userspace._files(('/usr/bin/tclsh', '/usr/bin/curl', '/usr/bin/dd'))
    if '/usr/lib/libtcl8.6.so' not in result:
        raise ValueError('expected Tcl 8.6 for the offline preview')
    result['/usr/lib/tcl8.6/init.tcl'] = (_SOURCE / 'init.tcl').read_bytes()
    result['/usr/bin/preview'] = PREVIEW
    return result
