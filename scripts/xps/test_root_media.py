"""Real EFI rejection tests on disposable media. Run as a script to build and boot."""
import os
from pathlib import Path
from random import Random
from struct import pack_into
import tempfile
from unittest.mock import patch
from zlib import crc32

if __package__:
    from . import btrfs_fixture, compare, efi_guest, guest_build, linux_control, root_media
else:
    import btrfs_fixture, compare, efi_guest, guest_build, linux_control, root_media


def challenge(work, loader, flat, initrd):
    """Use the very same admitted loader and supervisor on all four faulty disks."""
    media = efi_guest.media
    run = efi_guest.run

    def without_file(d, *args, **kwargs):
        # Format the same filesystem with a missing /initrd directory entry.
        if args[0] == 'mkfs.btrfs':
            (d / 'root/@/initrd').rename(d / 'root/@/other')
        return run(d, *args, **kwargs)

    def corrupt(d, image, data):
        if data != initrd:
            raise AssertionError('archive changed before media construction')
        if stage == 'file':
            with patch.object(efi_guest, 'run', without_file):
                media(d, image, data)
            return
        if stage == 'digest':
            # Correct size and valid Btrfs checksums, wrong file. Change the
            # last byte so a successful prefix comparison is insufficient.
            data = data[:-1] + bytes([data[-1] ^ 1])
        media(d, image, data)
        with (d / 'nvme.raw').open('r+b') as disk:
            if stage == 'GPT':
                # Backup header is otherwise valid. Its GUID disagrees with
                # the primary, so using the first working copy would be wrong.
                disk.seek(-512, 2)
                sector = bytearray(disk.read(512))
                sector[56] ^= 1
                pack_into('<I', sector, 16, 0)
                pack_into('<I', sector, 16, crc32(sector[:92]))
                disk.seek(-512, 2)
                disk.write(sector)
            elif stage == 'Btrfs':
                # Break the primary superblock's checksum, not the GPT or ESP.
                disk.seek(-efi_guest.ROOT_BYTES - (1 << 20) + 65536, 2)
                b = disk.read(1)
                disk.seek(-1, 1)
                disk.write(bytes([b[0] ^ 1]))

    for stage in ('GPT', 'Btrfs', 'file', 'digest'):
        with patch.object(efi_guest, 'media', corrupt):
            try:
                efi_guest.disk_boot(work, loader, flat, initrd)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: ' + stage:
                    raise
            else:
                raise AssertionError('entered the supervisor with a bad ' + stage)
        print('Rejected before supervisor:', stage, flush=True)


def wide_challenge(work, loader, flat, tree, receipt):
    """Exercise a data partition beyond 2 TiB, not just a high backup GPT."""
    volume = compare.boot_volume
    populate = root_media.SystemTree.populate
    first, count, size, start, end = volume._layout(direct=True)
    low = first + count
    high = low + (1 << 32)
    if high + volume.ROOT_BYTES // 512 > size // 512 - 33:
        raise AssertionError('no space for high-LBA fixture')

    def redirect(image, d, kernel):
        populate(image, d, kernel)
        # Both GPT copies are valid, even in the rejection cases. Partition
        # two is a decoy with the same prefix. Only the last GUID byte tells
        # it apart. The real filesystem starts at LBA 2^32 + the old offset.
        table = bytearray(start[1024:])
        table[256:384] = table[128:256]
        pack_into('<Q', table, 256 + 32, high)
        pack_into('<Q', table, 128 + 40, low + volume.ROOT_BYTES // 512 - 1)
        if mode != 'duplicate':
            table[128 + 31] ^= 1
        if mode == 'type':
            table[256 + 15] ^= 1
        with volume._regular(volume._directory(d) / 'nvme.raw', 'r+b') as disk:
            if (disk.seek(0, 2) != size or disk.seek(0) != 0 or
                    disk.read(len(start)) != start or disk.seek(-len(end), 2) != size - len(end) or
                    disk.read(len(end)) != end):
                raise AssertionError('unexpected initial disk')
            zero = bytes(1 << 20)
            for offset in range(0, volume.ROOT_BYTES, len(zero)):
                here = low * 512 + offset
                disk.seek(here)
                chunk = disk.read(len(zero))
                if len(chunk) != len(zero):
                    raise AssertionError('short disk read')
                if chunk != zero:
                    disk.seek(high * 512 + offset)
                    disk.write(chunk)
                    disk.seek(here)
                    disk.write(zero)
            for off, array, block in ((512, 1024, start[512:1024]),
                                      (size - 512, size - len(end), end[-512:])):
                header = bytearray(block)
                pack_into('<I', header, 88, crc32(table))
                pack_into('<I', header, 16, 0)
                pack_into('<I', header, 16, crc32(header[:92]))
                disk.seek(array)
                disk.write(table)
                disk.seek(off)
                disk.write(header)

    for mode in ('high', 'type', 'duplicate', 'ambiguous'):
        # For PARTUUID the unique match may be high. FSID mode deliberately
        # refuses two eligible Linux partitions, even if only one is valid.
        candidate = tree.by_uuid() if mode == 'ambiguous' else tree
        with patch.object(root_media.SystemTree, 'populate', redirect):
            try:
                result = efi_guest.boot_root(work, loader, flat, candidate, nvme=True)
            except ValueError as exc:
                if mode == 'high' or str(exc) != 'Form root rejected: root PARTUUID':
                    raise
            else:
                if mode != 'high' or result[:2] != receipt:
                    raise AssertionError('unexpected high-LBA result: ' + mode)
        print('Checked high-LBA GPT:', mode, flush=True)


def sibling_challenge(work, loader, flat, tree):
    """Repaired CRCs and two agreeing copies are insufficient for selection."""
    volume = compare.boot_volume
    populate = root_media.SystemTree.populate
    first, count, _, _, _ = volume._layout(direct=True)
    start = (first + count) * 512

    def damaged(image, d, kernel):
        populate(image, d, kernel)
        # Use the sealed filesystem in its new guest disk. Never change the
        # common fixture. Only the two DUP leaf copies may differ afterwards.
        data = bytearray(volume.ROOT_BYTES)
        with volume._regular(volume._directory(d) / 'nvme.raw', 'r+b') as disk:
            disk.seek(start)
            if disk.readinto(data) != len(data) or compare.efi_kernel.digest(data) != tree.digest:
                raise AssertionError('wrong sibling fixture')
            btrfs_fixture.damage_sibling(data, fault)
            disk.seek(start)
            changed = 0
            for off in range(0, len(data), 16384):
                leaf = data[off:off + 16384]
                if disk.read(16384) != leaf:
                    disk.seek(start + off)
                    disk.write(leaf)
                    changed += 1
            if changed != 2:
                raise AssertionError('wrong number of damaged leaf copies')

    for fault in ('back', 'name', 'index', 'sibling'):
        with patch.object(root_media.SystemTree, 'populate', damaged):
            try:
                efi_guest.boot_root(work, loader, flat, tree.by_uuid(), nvme=True)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: disk subvolume':
                    raise
            else:
                raise AssertionError('accepted inconsistent @ roster: ' + fault)
        print('Rejected inconsistent Btrfs references:', fault, flush=True)


_SUPERS = dict(A=65536, B=64 << 20, C=256 << 30)


def _super_fault(d, bad_crc, conflict):
    volume = compare.boot_volume
    first, count, size, head, tail = volume._layout(direct=True)
    start = (first + count) * 512
    length = root_media.system_bytes()
    if not _SUPERS['C'] + 4096 <= length <= size - start - len(tail):
        raise AssertionError('wrong system partition geometry')
    with volume._regular(volume._directory(d) / 'nvme.raw', 'r+b') as disk:
        fd = disk.fileno()
        info = os.fstat(fd)
        if info.st_nlink != 1 or info.st_size != size:
            raise AssertionError('wrong disposable disk')
        # Overlap the final read so even partial GPT pages stay in bounds.
        for base, expected in ((0, head), (size - len(tail), tail)):
            for offset in range(0, len(expected), 4096):
                pos = min(offset, len(expected) - 4096)
                if os.pread(fd, 4096, base + pos) != expected[pos:pos + 4096]:
                    raise AssertionError('unexpected GPT')
        pages = {}
        for label, address in _SUPERS.items():
            page = bytearray(os.pread(fd, 4096, start + address))
            if (len(page) != 4096 or page[64:72] != b'_BHRfS_M' or
                    page[48:56] != address.to_bytes(8, 'little') or
                    page[112:120] != length.to_bytes(8, 'little') or
                    page[:4] != btrfs_fixture._crc(page[32:]) or
                    page[4:48] + page[56:] != pages.get('A', page)[4:48] + pages.get('A', page)[56:]):
                raise AssertionError('unexpected original superblock ' + label)
            pages[label] = page
        for label, page in pages.items():
            if label in bad_crc:
                page[0] ^= 1
            elif label == 'C' and conflict:
                if conflict == 'address':
                    page[48:56] = pages['B'][48:56]
                elif conflict == 'metadata':
                    page[-1] ^= 1
                else:
                    raise AssertionError(conflict)
                page[:4] = btrfs_fixture._crc(page[32:])
            else:
                continue
            if os.pwrite(fd, page, start + _SUPERS[label]) != 4096:
                raise AssertionError('short superblock write')


def super_challenge(work, loader, flat, files, receipt):
    root = work / 'super'
    root.mkdir()
    files = dict(files)
    files['/sbin/init'] = files.pop('/init')
    names = {part for name in files for part in (Path(name), *Path(name).parents)
             if part != Path('/')}
    for index in range(4096 - len(names)):
        name = f'/xx{index:04d}'
        if Path(name) in names:
            raise AssertionError('super fixture path collision')
        files[name] = b''
        names.add(Path(name))
    if len(names) != 4096 or efi_guest.ROOT_ERRORS[81 - 65] != 'disk Btrfs':
        raise AssertionError('unexpected entry count or refusal mapping')
    tree = root_media.prepare_system(root, files).by_uuid()
    populate = root_media.SystemTree.populate

    def damaged(image, d, kernel):
        if image is not tree or d.parent != root:
            raise AssertionError('unexpected guest snapshot')
        populate(image, d, kernel)
        _super_fault(d, bad_crc, conflict)

    for bad_crc, conflict in (('', ''), ('A', ''), ('B', ''), ('C', ''),
                              ('AB', ''), ('AC', ''), ('BC', ''),
                              ('', 'metadata'), ('', 'address'), ('A', 'metadata')):
        refuse = len(bad_crc) >= 2 or bool(conflict)
        with patch.object(root_media.SystemTree, 'populate', damaged):
            try:
                result = efi_guest.boot_root(root, loader, flat, tree, nvme=True)
            except efi_guest.RootRejected as exc:
                if not refuse or exc.reason != 'disk Btrfs':
                    raise
            else:
                if refuse or result[:2] != receipt:
                    raise AssertionError(('unexpected superblock result', bad_crc, conflict))
        print('Checked superblocks: bad CRC', bad_crc or '-', 'conflict', conflict or '-', flush=True)


def chunk_challenge(work, loader, flat):
    """A real level-one tree, and four faults with both DUP CRCs repaired."""
    d = work / 'chunk-control'
    d.mkdir(mode=0o700)
    nonce = os.urandom(16).hex()
    files = compare.system_tree(compare.init_files(compare.arch_userspace.files()), nonce)
    tree = compare.chunk_linux.allocate(d, files)
    verify_catalog(d, loader, flat, tree, nonce)


def verify_catalog(work, loader, flat, tree, nonce):
    volume = compare.boot_volume
    populate = root_media.SystemTree.populate
    first, count, size, start, end = volume._layout(direct=True)
    base = (first + count) * 512
    with volume._regular(tree.partition, 'rb') as stream:
        geometry = compare.chunk_fixture.inspect(stream)
    out, err, log = efi_guest.observe_root(work, loader, flat, tree, nvme=True)
    live = compare.live_service(out + err, nonce)
    if log != b'Form Kernel: x86_64\n':
        raise AssertionError('unexpected supervisor log')
    print('Booted allocated chunk tree:', geometry, live['after_cs'], flush=True)

    def corrupt(image, d, kernel):
        populate(image, d, kernel)
        # Change only the newly generated per-boot GPT, never the source.
        with volume._regular(volume._directory(d) / 'nvme.raw', 'r+b') as disk:
            if (disk.seek(0, 2) != size or disk.seek(0) != 0 or
                    disk.read(len(start)) != start or disk.seek(-len(end), 2) != size - len(end) or
                    disk.read(len(end)) != end):
                raise AssertionError('unexpected chunk fixture layout')
            for pos, old, new in edits:
                disk.seek(base + pos)
                if disk.read(len(old)) != old or new == old or len(new) != len(old):
                    raise AssertionError('stale chunk fixture')
            for pos, old, new in edits:
                disk.seek(base + pos)
                if disk.write(new) != len(new):
                    raise AssertionError('short fault write')

    for case in ('separator', 'generation', 'overlap', 'usage'):
        with volume._regular(tree.partition, 'rb') as stream:
            edits = compare.chunk_fixture.edits(stream, case)
        if len(edits) != 2 or edits[0][0] == edits[1][0] or edits[0][1:] != edits[1][1:]:
            raise AssertionError('expected two distinct mirror locations')
        with patch.object(root_media.SystemTree, 'populate', corrupt):
            try:
                efi_guest.boot_root(work, loader, flat, tree, nvme=True)
            except efi_guest.RootRejected as exc:
                if exc.reason != 'disk Btrfs':
                    raise
            else:
                raise AssertionError('accepted bad chunk tree: ' + case)
        print('Rejected before supervisor: chunk', case, flush=True)


def direct_challenge(work, loader, flat, files, receipt):
    """No-initrd positive and isolated failures in key, GPT binding and data."""
    d = work / 'direct'
    d.mkdir()
    files = dict(files)
    files['/sbin/init'] = files.pop('/init')
    files['/payload'] = Random(42).randbytes(8192) + b'tree check\n'
    tree = root_media.prepare(d, files)
    if efi_guest.boot_root(d, loader, flat, tree)[:2] != receipt:
        raise AssertionError('direct tree changed the mount observer receipt')
    single = d / 'single'
    single.mkdir()
    legacy = root_media.prepare_default(single, files)
    if (legacy.archive != tree.archive or
            efi_guest.boot_root(single, loader, flat, legacy)[:2] != receipt or
            efi_guest.boot_root(d, loader, flat, tree.by_uuid(), nvme=True)[:2] != receipt):
        raise AssertionError('different default, explicit @ or UUID receipts')
    print('Single default, explicit @ and verified filesystem UUID agree', flush=True)
    wide_challenge(d, loader, flat, tree, receipt)
    sibling_challenge(d, loader, flat, tree)
    fsid = tree.fsid()
    last = '0' if fsid[-1] != '0' else '1'
    uuid = compare.boot_volume.root_options(fsid)
    options = compare.boot_volume.ROOT_OPTIONS
    wrong = options.replace('root=PARTUUID=5', 'root=PARTUUID=4')
    if options == wrong:
        raise AssertionError('fixture partition changed')
    # Same real tree, no fault in Btrfs itself. Change exactly one file byte
    # in the independently expected tree, keeping every record size intact.
    files['/payload'] = files['/payload'][:-2] + b'!\n'
    stale = root_media.expected(files)
    if len(stale) != len(tree.archive) or sum(a != b for a, b in zip(stale, tree.archive)) != 1:
        raise AssertionError('expected a single-byte change')
    for stage, option, candidate in (
            ('direct root options', options.replace(' ro ', ' rw '), tree),
            ('direct root options', options.replace('rootflags=subvol=@ ', ''), tree),
            ('root PARTUUID', wrong, tree),
            ('root UUID', uuid.replace(fsid, fsid[:-1] + last), tree),
            ('direct root options', uuid.replace(' ro ', ' rw '), tree),
            ('direct root options', uuid.replace(' ro ', ' '), tree),
            ('direct root options', uuid.replace(' ro ', ' rootfstype=ext4 ro '), tree),
            ('direct root options', uuid.replace(fsid, '00000000-0000-0000-0000-000000000000'), tree),
            ('direct root options', uuid + ' ' + options.split()[0], tree),
            ('direct root options', uuid.replace('subvol=@ ', 'subvol=@home '), tree),
            ('digest', options, root_media.SystemTree(tree.partition, tree.digest, stale))):
        with patch.object(compare.boot_volume, 'ROOT_OPTIONS', option):
            try:
                efi_guest.boot_root(d, loader, flat, candidate)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: ' + stage:
                    raise
            else:
                raise AssertionError('unexpected supervisor entry with invalid ' + stage)
        print('Rejected before direct /sbin/init:', stage, flush=True)


def subvolume_challenge(work, loader, flat, initrd, receipt):
    """Require a selected, checksummed Zstd file and preserve plain media."""
    media, run = efi_guest.media, efi_guest.run

    def plain(d, *args, **kwargs):
        if args[0] == 'mkfs.btrfs':
            # Same scratch-only GPT and kernel, ordinary top-level file.
            if args[-5:-1] != ('--subvol', 'default:@', '--compress', 'zstd:3'):
                raise AssertionError('media profile changed')
            (d / 'root/initrd').rename(d / 'decoy')
            (d / 'root/@/initrd').rename(d / 'root/initrd')
            (d / 'root/@').rename(d / 'empty')
            args = [*args[:-5], args[-1]]
            args[args.index('-m') + 1] = 'single'
        return run(d, *args, **kwargs)

    with patch.object(efi_guest, 'run', plain):
        if efi_guest.disk_boot(work, loader, flat, initrd)[:2] != receipt:
            raise AssertionError('plain top-level Btrfs regression')
    print('Plain top-level and compressed default root agree', flush=True)

    def alter(d, image, data):
        media(d, image, data)
        part = bytearray((d / 'root.btrfs').read_bytes())
        loc = btrfs_fixture.locate(part)
        if loc.length < 8192 or not all((loc.chunk_mirror, loc.default_mirror, loc.checksum_mirror)):
            raise AssertionError('need mirrored metadata and multiple sectors in the extent')
        ranges = []

        def both(leaf, copy):
            btrfs_fixture.repair_leaf(part, leaf)
            part[copy:copy+16384] = part[leaf:leaf+16384]
            ranges.extend(((leaf, 16384), (copy, 16384)))

        if stage == 'default':
            pack_into('<Q', part, loc.default_id, 5)
            both(loc.default_leaf, loc.default_mirror)
        elif stage == 'checksum':
            # The original file data and the package digest are untouched.
            # Flip only the last sector's checksum in both metadata nodes.
            part[loc.last_checksum] ^= 1
            both(loc.checksum_leaf, loc.checksum_mirror)
        elif stage in ('padding', 'length'):
            last = stage == 'padding'
            pos = loc.frame + loc.length - 1 if last else loc.frame + 5
            if last and part[pos] != 0:
                raise AssertionError('expected zero-filled last sector')
            part[pos] ^= 1
            # Repair filesystem checksums to isolate the inner decoder.
            btrfs_fixture.repair_sector(part, loc, last=last)
            ranges.extend(((pos & ~4095, 4096), (loc.checksum_leaf, 16384),
                           (loc.checksum_mirror, 16384)))
        elif stage == 'disagree':
            # A valid CRC on each side must not hide a disagreement in
            # the unused area between the descriptors and the payload.
            part[loc.default_mirror + 4096] ^= 1
            btrfs_fixture.repair_leaf(part, loc.default_mirror)
            ranges.append((loc.default_mirror, 16384))
        elif stage == 'both':
            for leaf in (loc.checksum_leaf, loc.checksum_mirror):
                part[leaf] ^= 1
                ranges.append((leaf, 16384))
        else:
            # Require recovery from a damaged complete primary or mirror.
            # Flip actual used bytes, not just the checksum field. Damage
            # both SYSTEM and METADATA to exercise both lookup paths.
            primary = stage == 'primary'
            for leaf in (loc.chunk_leaf if primary else loc.chunk_mirror,
                         loc.default_leaf if primary else loc.default_mirror):
                part[leaf + 48] ^= 1
                ranges.append((leaf, 16384))
        with (d / 'nvme.raw').open('r+b') as disk:
            start = disk.seek(-efi_guest.ROOT_BYTES - (1 << 20), 2)
            for off, length in ranges:
                if off < 0 or off + length > len(part):
                    raise AssertionError('fixture write outside partition')
                disk.seek(start + off)
                disk.write(part[off:off+length])

    for stage in ('primary', 'secondary'):
        with patch.object(efi_guest, 'media', alter):
            if efi_guest.disk_boot(work, loader, flat, initrd)[:2] != receipt:
                raise AssertionError('incorrect recovery from damaged ' + stage)
        print('Read intact duplicate after damage to', stage, flush=True)

    for stage in ('default', 'checksum', 'length', 'padding', 'both', 'disagree'):
        with patch.object(efi_guest, 'media', alter):
            try:
                efi_guest.disk_boot(work, loader, flat, initrd)
            except ValueError as exc:
                expected = 'Btrfs' if stage == 'disagree' else 'file'
                if str(exc) != 'Form root rejected: ' + expected:
                    raise
            else:
                raise AssertionError('invalid Btrfs ' + stage + ' admitted')
        print('Rejected before publication: Btrfs', stage, flush=True)


def firmware_challenge(work, loader, flat, initrd):
    """Keep the PE, entry and supervisor fixed. Mutate only the ESP RAM disk."""
    write = efi_guest.populate

    def corrupt(d, image, data, *, display):
        if data != initrd:
            raise AssertionError('RAM disk changed before boot manager')
        write(d, image, replacement, display=display)

    for stage, replacement in [('Linux EFI RAM disk protocol', initrd[:-4]),
                               ('digest', initrd[:-1] + bytes([initrd[-1] ^ 1]))]:
        with patch.object(efi_guest, 'populate', corrupt):
            try:
                efi_guest.boot(work, loader, flat, initrd)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: ' + stage:
                    raise
            else:
                raise AssertionError('booted with a mismatched ' + stage)
        print('Rejected boot manager delivery:', stage, flush=True)


def compressed_challenge(work, loader, flat, archive, receipt):
    """Carrier digest is correct in every case. Require the decoder and second receipt."""
    frame = linux_control.zstd(work, archive)
    for boot in (efi_guest.boot, efi_guest.disk_boot):
        if boot(work, loader, flat, frame, expanded=archive)[:2] != receipt:
            raise AssertionError('different guest output after Zstandard expansion')
    if not frame[4] & 4:
        raise AssertionError('fixture must have a content checksum')

    def wrong(data):
        return data[:-1] + bytes([data[-1] ^ 1])

    for carrier, plain, reason in (
            (frame[:-1], archive, 'Zstandard frame'),
            (wrong(frame), archive, 'Zstandard frame'),
            (frame + frame, archive, 'Zstandard frame'),
            (frame[:4] + bytes([frame[4] | 8]) + frame[5:], archive, 'Zstandard frame'),
            (frame, archive[:-1], 'Zstandard frame'),
            (frame, wrong(archive), 'expanded digest')):
        try:
            efi_guest.boot(work, loader, flat, carrier, expanded=plain)
        except ValueError as exc:
            if str(exc) != 'Form root rejected: ' + reason:
                raise
        else:
            raise AssertionError('accepted invalid ' + reason)
        print('Rejected before publication:', reason, flush=True)


def early_challenge(work, loader, flat, archive, receipt):
    """The first member is uncompressed. Only a real trailer starts the frame."""
    joined, output = linux_control.early_frame(work, archive)
    member, cut = linux_control._early()
    for boot in (efi_guest.boot, efi_guest.disk_boot):
        if boot(work, loader, flat, joined, expanded=output)[:2] != receipt:
            raise AssertionError('different guest output with the early archive')
    # Correct carrier digest even for these malformed boundaries. Reject
    # them in the loader, not on a downstream user-space parse error.
    for carrier, expanded, reason in (
            (joined[:54] + b'ffffffff' + joined[62:], output, 'Zstandard frame'),
            (joined[:cut+121] + b'!' + joined[cut+122:], output, 'Zstandard frame'),
            (joined[:len(member)+3], output, 'Zstandard frame'),
            (joined, output[:cut], 'Zstandard frame'),
            (joined, b'!' + output[1:], 'expanded digest')):
        try:
            efi_guest.boot(work, loader, flat, carrier, expanded=expanded)
        except ValueError as exc:
            if str(exc) != 'Form root rejected: ' + reason:
                raise
        else:
            raise AssertionError('accepted invalid early archive: ' + reason)
        print('Rejected early archive:', reason, flush=True)


def init_challenge(work, loader, flat, files, receipt):
    link = linux_control.Link
    if files.keys() & {'/sbin/start', '/sbin/target', '/sbin/missing'}:
        raise AssertionError('init challenge path collision')
    chain = {**files, '/init': link('sbin/start'), '/sbin/start': link('/sbin/target'),
             '/sbin/target': files['/init']}
    good = linux_control.newc(chain)
    if efi_guest.boot(work, loader, flat, good)[:2] != receipt:
        raise AssertionError('linked init changed observer receipt')

    # Match the entire mode-through-name suffix, not a mode inside the ELF.
    name = b'sbin/target\0'
    fields = (0, 0, 1, 0, len(files['/init']), 0, 0, 0, 0, len(name), 0)
    suffix = ''.join(f'{v:08x}' for v in fields).encode() + name
    executable = b'000081ed' + suffix
    if good.count(executable) != 1:
        raise AssertionError('expected one executable target header')
    denied = good.replace(executable, b'000081a4' + suffix, 1)
    refused = (126, b'', b'', b'Form Kernel: x86_64\nForm Kernel: executable refused\n')
    for stage, archive in (
            ('dangling', linux_control.newc({**chain, '/sbin/start': link('/sbin/missing')})),
            ('cycle', linux_control.newc({**chain, '/sbin/start': link('/init')})),
            ('non-executable', denied)):
        if efi_guest.boot(work, loader, flat, archive) != refused:
            raise AssertionError('unexpected init refusal: ' + stage)


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        # Reuse the same checked loader and supervisor for the mount
        # observer, direct Arch boot and all refusal cases.
        loader, flat = compare._images(work, pkg)
        files, parse = compare._observer(work, pkg, 'mounts')
        # Multiple compressed extents, multiple sectors in the first,
        # and a final partial sector. Use deterministic public test bytes.
        payload = Random(23).randbytes(12000) + bytes(range(250)) * 1600
        initrd = linux_control.newc({**files, '/payload': payload})
        if len(initrd) % 4096 == 0:
            raise AssertionError('need a partial last sector')
        status, out, _, _ = efi_guest.disk_boot(work, loader, flat, initrd)
        receipt = parse(out)
        if status or receipt.get('pid') != 1 or receipt.get('uid') != 0:
            raise AssertionError('healthy image did not start the PID 1 client')
        if efi_guest.boot(work, loader, flat, initrd)[:2] != (status, out):
            raise AssertionError('different boot manager and bare disk results')
        init_challenge(work, loader, flat, files, (status, out))
        subvolume_challenge(work, loader, flat, initrd, (status, out))
        compressed_challenge(work, loader, flat, initrd, (status, out))
        early_challenge(work, loader, flat, initrd, (status, out))
        direct_challenge(work, loader, flat, files, (status, out))
        super_challenge(work, loader, flat, files, (status, out))
        chunk_challenge(work, loader, flat)
        firmware_challenge(work, loader, flat, initrd)
        challenge(work, loader, flat, initrd)


if __name__ == '__main__':
    main()
