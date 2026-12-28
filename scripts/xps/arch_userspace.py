"""Offline Arch x86-64 DT_NEEDED closure. Assumes a stable trusted system tree."""
import os
from pathlib import Path
import re
import stat
import subprocess

SYSTEMD = "/usr/lib/systemd/systemd"
PRIVATE = "/usr/lib/systemd"
LOADER = "/lib64/ld-linux-x86-64.so.2"
# DT_NEEDED alone misses the executable for starting services and dlopen
# dependencies used by PID 1 to create its first API mounts.
ROOTS = (SYSTEMD, PRIVATE + "/systemd-executor", "/bin/sh", "/usr/bin/echo", "/usr/bin/cat",
         "/usr/bin/sleep", "/usr/bin/sync", "/usr/bin/stat", "/usr/bin/id", "/usr/bin/uname",
         "/usr/bin/systemctl", "/usr/lib/libmount.so.1",
         "/usr/lib/libcap.so.2", "/usr/lib/libseccomp.so.2", "/usr/lib/libkmod.so.2")
MAX_FILES = 96
MAX_BYTES = 64 << 20


def _name(name):
    if not re.fullmatch(r"[A-Za-z0-9_+][A-Za-z0-9_.+-]{0,254}", name):
        raise ValueError(name)
    return name


def _host(guest):
    path = Path({"/bin/sh": "/usr/bin/sh", LOADER: "/usr/lib/" + Path(LOADER).name}.get(guest, guest))
    if str(path.parent) not in ("/usr/lib", PRIVATE, "/usr/bin"):
        raise ValueError(guest)
    for parent in reversed(path.parents):
        info = parent.lstat()
        if not stat.S_ISDIR(info.st_mode) or info.st_uid or info.st_mode & 0o022:
            raise ValueError(parent)
    for _ in range(10):
        _name(path.name)
        info = path.lstat()
        if info.st_uid != 0:
            raise ValueError(path)
        if stat.S_ISLNK(info.st_mode):
            path = path.with_name(_name(os.readlink(path)))
            continue
        if not stat.S_ISREG(info.st_mode) or info.st_mode & 0o022 or not info.st_mode & 4:
            raise ValueError(path)
        return path
    raise ValueError(guest)


def _run(*args):
    return subprocess.check_output(args, env={"LC_ALL": "C"}, text=True, timeout=5)


def _dependencies(metadata, *, owner=None):
    for which, directory in re.findall(r"\((RUNPATH|RPATH)\).*?\[(.*?)\]", metadata):
        # Some packaged tools name the same directory used below. No search
        # list, path expansion, or additional host lookup is introduced.
        # A GTK dependency declares a private directory for optional
        # plugins. The archive never looks up or includes those plugins.
        if (owner == '/usr/lib/libtinysparql-3.0.so.0' and
                (which, directory) == ('RUNPATH', '/usr/lib/tinysparql-3.0')):
            continue
        if directory != PRIVATE and (which, directory) != ("RUNPATH", "/usr/lib"):
            raise ValueError(directory)
    for interp in re.findall(r"Requesting program interpreter: (.*?)\]", metadata):
        if interp not in (LOADER, "/usr/lib/ld-linux-x86-64.so.2"):
            raise ValueError(interp)
        yield interp
    for name in re.findall(r"\(NEEDED\).*?\[(.*?)\]", metadata):
        directory = PRIVATE if name.startswith(("libsystemd-core-", "libsystemd-shared-")) else "/usr/lib"
        yield directory + "/" + _name(name)


def _files(roots, *, gtk_work=None) -> dict[str, bytes]:
    result = {}
    pending = dict.fromkeys(roots)
    remaining = MAX_BYTES
    while pending:
        guest, _ = pending.popitem()
        path = _host(guest)
        english = gtk_work is not None and guest == '/usr/lib/libicudata.so.78'
        limit = MAX_BYTES if english else remaining
        if len(result) >= MAX_FILES or path.stat().st_size > limit:
            raise ValueError("Arch guest input exceeds budget")
        package = _run("/usr/bin/pacman", "-Qqo", str(path))
        data = path.read_bytes()
        if english:
            if package != 'icu\n':
                raise ValueError('unexpected ICU package owner')
            if __package__:
                from . import gtk_locale
            else:
                import gtk_locale
            data = gtk_locale.english(gtk_work, data)
        if len(data) > remaining:
            raise ValueError('Arch guest input exceeds budget')
        if not data.startswith(b"\x7fELF\x02\x01"):
            raise ValueError(path)
        result[guest] = data
        remaining -= len(data)
        for dep in _dependencies(_run("/usr/bin/readelf", "-Wld", str(path)), owner=guest if gtk_work is not None else None):
            if dep not in result:
                pending[dep] = None
    return result


def files() -> dict[str, bytes]:
    return _files(ROOTS)


def sparse_files() -> dict[str, bytes]:
    return _files(("/bin/sh", "/usr/bin/sha256sum", "/usr/bin/sleep"))


def console_tools() -> dict[str, bytes]:
    return _files(("/usr/bin/stty", "/usr/bin/head"))


def editor_tools() -> dict[str, bytes]:
    # Use only the public Linux console description, no user inputrc or terminfo.
    name = '/usr/share/terminfo/l/linux'
    path = Path(name)
    info = path.lstat()
    if (path.resolve(strict=True) != path or not stat.S_ISREG(info.st_mode) or info.st_uid
            or info.st_mode & 0o022 or not 12 <= info.st_size <= 65536
            or _run('/usr/bin/pacman', '-Qqo', name) != 'ncurses\n'):
        raise ValueError('invalid Linux console description')
    with path.open('rb') as f:
        raw = f.read(65537)
    if len(raw) != info.st_size or raw[:2] not in (b'\x1a\x01', b'\x1e\x02'):
        raise ValueError('changed Linux console description')
    return {**_files(('/usr/bin/stty',)), name: raw}


def nano_tools() -> dict[str, bytes]:
    return {**editor_tools(), **_files(('/usr/bin/nano',))}


def hard_files() -> dict[str, bytes]:
    return _files(("/bin/sh", "/usr/bin/rm", "/usr/bin/stat", "/usr/bin/sleep", "/usr/bin/cat"))


def link_files() -> dict[str, bytes]:
    return _files(("/bin/sh", "/usr/bin/sha256sum", "/usr/bin/stat", "/usr/bin/sleep"))


def link_tools() -> dict[str, bytes]:
    return _files(("/bin/sh", "/usr/bin/chmod", "/usr/bin/mount", "/usr/bin/umount", "/usr/bin/ln",
                   "/usr/bin/chown", "/usr/bin/stat", "/usr/bin/sleep"))


def allocation_files() -> dict[str, bytes]:
    return _files(("/bin/sh", "/usr/bin/mount", "/usr/bin/umount", "/usr/bin/fallocate",
                   "/usr/bin/stat", "/usr/bin/sleep"))
