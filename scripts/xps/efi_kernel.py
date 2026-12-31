"""Construct an ephemeral x64 EFI guest from one checked Form build. No installer."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
from struct import pack, unpack_from

if __package__:
    from .guest_build import run
else:
    from guest_build import run

# Match the checked EfiLoad low reservation. The separate 1 GiB high
# arena is not part of the firmware image and starts at or above 4 MiB.
LOW_BASE = 0x100000
LOW_BYTES = 768 * 4096
PROFILE = '3a56ba3038192f0b0081057c15a0804cf10800f48560ca8cfdae8d2d31941585'
# Reviewed mathematical interface, not derived from the file being admitted.
APPROVAL = 'c4eb738da617b74a648b7b1deaed3c17fb565a67421520510766ffc11037e06f'
MODULES = ('EfiEntry', 'EfiLoad', 'EfiRamdisk', 'EfiMap', 'EfiCover', 'NvQueue', 'NvGrant', 'NvController', 'RootGpt', 'BtMap', 'BtCatalog', 'BtFile', 'RootDigest',
           'ZBits', 'ZFse', 'ZTables', 'ZTree', 'ZLiterals', 'ZEmit', 'ZSequences', 'ZContent', 'ZFrame',
           'BtFrame', 'BtChecks', 'BtZip', 'BtStripe', 'BtPair', 'EarlyFrame', 'RootBoot', 'EfiOptions', 'EfiText',
           'SubvolNumber', 'MountHints', 'SubvolFields', 'DiskKey', 'FwDisk', 'DiskPack', 'DiskNode', 'DiskNames', 'DiskOrder',
           'DiskRoster', 'DiskTop', 'DiskTree', 'DiskBoot', 'EfiVideo', 'PciPlace', 'PciProbe', 'PciRoute',
           'DiskGaps', 'DiskPrealloc', 'DiskSparse',
           'BtWarm', 'BtPivot', 'BtPage', 'BtSeek', 'BtServe',
           'HomeOption', 'HomePath', 'HomeView', 'BoardRange', 'BoardPorts', 'BoardRoot', 'Board', 'EfiStation', 'EfiConsent',
           'EfiRoster', 'EfiTables', 'EfiCores', 'EfiSweep', 'EfiPark', 'EfiLaunch', 'EfiTwin')
DEPS = ('Words', 'Frame', 'Virtual', 'EfiPlan', 'EfiWindow', 'EfiLayout', 'EfiRamPlan',
        'EfiMapPlan', 'EfiCoverPlan', 'NvQueuePlan', 'NvGrantPlan', 'NvPlan', 'RootGptPlan',
        'BtBallot', 'BtMapFlow', 'BtAddPlan', 'BtLeafWidePlan', 'BtFindPlan', 'BtIndexPlan',
        'BtFilePlan', 'RootDigestPlan', 'ZBitsPlan', 'ZFsePlan', 'ZTablesPlan', 'ZTreePlan',
        'ZLiteralsPlan', 'ZEmitPlan', 'ZSequencesPlan', 'ZContentPlan', 'ZFramePlan',
        'BtFramePlan', 'BtChecksPlan', 'BtZipPlan', 'BtStripePlan', 'BtPairPlan',
        'Logic', 'NewcExtentFlow', 'EarlyFramePlan', 'RootPlan', 'PvOfferPlan',
        'EfiOptionsPlan', 'EfiTextPlan', 'SubvolNumberPlan', 'MountHintsPlan', 'SubvolFieldsPlan',
        'DiskKeyPlan', 'FwDiskPlan', 'FwSidePlan', 'DiskLayout', 'DiskBounds', 'DiskPackPlan', 'DiskNodePlan',
        'DiskNamesPlan', 'DiskRightsPlan', 'DiskUtfPlan', 'DiskOrderPlan', 'DiskRosterPlan', 'DiskTopPlan',
        'DiskTreePlan', 'DiskBootPlan', 'EfiVideoPlan', 'PciPlacePlan', 'PciProbePlan', 'PciRoutePlan',
        'DiskGapsPlan', 'DiskPreallocPlan', 'DiskSparsePlan',
        'BtWarmPlan', 'BtPivotPlan', 'BtPagePlan', 'BtSeekPlan', 'BtServePlan',
        'HomeOptionPlan', 'HomePathPlan', 'HomePathLaw', 'HomeViewPlan',
        'BoardRangePlan', 'BoardPortsPlan', 'BoardRootPlan', 'BoardPlan',
        'EfiStationPlan', 'EfiConsentPlan',
        'EfiRosterPlan', 'EfiTablesPlan', 'EfiCoresPlan', 'EfiSweepPlan', 'EfiParkPlan', 'EfiLaunchPlan', 'EfiTwinPlan')
# After relocation, only the pointer at .rodata+0 must be fixed up by
# firmware. The RIP-relative load at RVA 0x10ae targets RVA 0x20000.
# In addition to the x64 and PCI adapters, trust the APIC queries, IPI,
# clock, startup-page relocation, mixed-mode trampoline, AP shadow
# projection, user transitions and interrupts. Check all
# emitted RX bytes, including the smWorker relocation at raw offset 0x367.
ADAPTER = '4a10e2ade1a5bcbad108bee01e2995a1aa7e6546a72da383199da6292cb66018'
RAW_SIZE = 3304
RX_SIZE = 126212
RX_FILE = 0x1ee00
DATA_RVA = 0x20000
DATA_FILE = 0x1f200
LINKED = 8240
# Hash the ordered assembly files and the complete operation/effect
# report together, separated by NULs (none of the parts are binary).
# The independently checked ELF, ABI relocation and PE links still apply.
NATIVE_APPROVAL = '9aa7d66d143375c80aa1a70878d3c16c49ef12c4a966212fedc54c57d719b56c'
DESK_APPROVAL = '71019b036a82921bff28b134db7e2710c044d559478cce964665b58fdbae1f0c'
WORK = {
    'NativeBoot': '191cff3a5adf019053547ff0c087dd16d1592b64047959176a82fb81f0065a4e',
    'DeskFirmware': '5f07cc75a78d73229bbdef1d5220ac14f3d00e690931e69b37d1bb6b234257c3',
    'EfiProfile': '9a456e7742df1d4a1806f79633f8faaed64fd2ccbc77ad70db87ffa213096912',
    'BootContract': 'dd9328b7ca5f6faf4d3a0489eb197fe090c53fb8b374e9bd147c15a88361304d',
    'MountContract': '0ead65524542cac98d798dd3bcbc71d964cf696e7ad36faaac632e200ffb6cf4',
    'SocketContract': '97cbe5b9357a47ddb68370b1de0dc7250101533152bd13762e93d602f0f90ee5',
    'DeviceContract': '1e3777bb3f23d5842479ea9773f947499a6b482042c78d6b70ee7828b87f1ae4',
    'TtyContract': '2663017c4bd6e684fd2f03ec6a2bdbcc16d8e0a3bd233f3f48cda47c8cbfaea9',
    'LockContract': 'd7901b0f566046658531612a920e9258adbf6458e28d4a1ef54d0849d89d7b88',
    'NoticeContract': '3bbcdfaa04dc3d2e3b93315f52366661dc2f4da5a3d3ad8b280492ef7e902cb0',
    'RouteContract': '86a696126c7ba041ccd89a0cfa16f1ef3a701f12bf1d6c004d3d7da68a170bc3',
    'GroupContract': '2144a05d53c130e9faf83b0148f786efa089ce5a149fef6ffe98be9329c8e607',
    'RuntimeContract': '050617fe3f3a4144dfb9519c8ced5f47c836e3256f64c02172c072f2b525b18a',
}
DATA = b'''
.section .rodata
.balign 8
.globl packageAddress
packageAddress: .quad packageStart
packageStart: .incbin "payload.bin"
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def _inputs(root):
    kernel = root / 'scripts/kernel'
    compiler = digest((root / 'form').read_bytes())
    require((root / 'bootstrap/form.sha256').read_text() in
            (compiler + '\n', compiler + '  form\n'), 'unexpected Form executable')
    profile = (kernel / 'EfiProfile.form').read_bytes()
    require(digest(profile) == PROFILE, 'review EFI architecture before building')
    require(profile.endswith(b'\ncontract ' + APPROVAL.encode() + b'\n'), 'unexpected EFI contract')
    # Share the normal publisher's evidence pin, including the quotation
    # adapter. Do not accept an old pre-built ELF or an arbitrary gate.
    q = kernel / 'machine'
    names = [p.name for pat in ('*.form', '*.awk', 'check.sh') for p in sorted(q.glob(pat))]
    evidence = digest(run(q, 'sha256sum', '--', *names))
    pins = re.findall(r'\$\{evidence%% \*\} == ([0-9a-f]{64})', (kernel / 'build.sh').read_text())
    require(pins == [evidence], 'missing or changed machine evidence')
    gate = digest((kernel / 'check-model.sh').read_bytes())
    require(re.findall(r'\$work == ([0-9a-f]{64})', (kernel / 'build.sh').read_text()) == [gate],
            'missing or changed work gate')
    return profile, compiler, evidence, gate


def _text(elf):
    # machine/check.sh also checks the ELF layout, every translated
    # instruction and the mapping back to the source declarations.
    require(len(elf) >= DATA_RVA + 9 and elf[:6] == b'\x7fELF\x02\x01' and
            unpack_from('<QQ', elf, 24) == (0x401000, 64), 'wrong EFI twin')
    require(unpack_from('<II6Q', elf, 120) ==
            (1, 5, 4096, 0x401000, 0x401000, RX_SIZE, RX_SIZE, 4096), 'unexpected twin RX')
    text = elf[4096:4096+RX_SIZE]
    require(digest(text[:RAW_SIZE]) == ADAPTER, 'unreviewed EFI ABI or relocation')
    return text


def _work(contract, parts, report):
    expected = {'EfiProfile': len(MODULES), 'RouteContract': 9, 'DeskFirmware': 15,
                'NativeBoot': 62}.get(contract, 2)
    require(len(parts) == expected and
            all(parts) and report and
            not any(b'\0' in x for x in (*parts, report)) and
            digest(b'\0'.join((*parts, report))) == WORK[contract], 'wrong boot assembly or work')
    require(report.count(b'machine module=1 sha256=' + digest(parts[0]).encode() + b' effects=') == 1,
            'missing raw boot entry')


def _link(root, work, src, contract, pin, modules, dependencies, rows, tail=b''):
    inputs = _inputs(root)
    profile = (src / (contract + '.form')).read_bytes()
    require(digest(profile) == pin, f'unexpected {contract} profile')
    q = work / 'q'
    q.mkdir()
    shutil.copytree(root / 'scripts/kernel/machine', q / 'machine')
    for module in dependencies:
        shutil.copy(src / (module + '.form'), q)
    # Check all peers in one admission. Nothing is assembled until the
    # receipts and operation/traffic correspondence have passed on this set.
    kernel = root / 'scripts/kernel'
    run(root, 'bash', kernel / 'check-model.sh', '--preflight')
    out = work / 'checked'
    out.mkdir()
    # Separate guest probes use their own profile pins. The firmware
    # entrances have distinct, externally approved mathematical contracts.
    approval = {'EfiProfile': ':' + APPROVAL, 'DeskFirmware': ':' + DESK_APPROVAL,
                'NativeBoot': ':' + NATIVE_APPROVAL}.get(contract, '')
    results = run(work, root / 'form', '--assembly-set', '--architecture',
                  '2:' + pin + approval + ' ' + ' '.join(modules), src / (modules[0] + '.form'), out)
    start = b'target=x86-64-system (not cycles)\n'
    require(results.count(start) == 1 and {p.name for p in out.iterdir()} ==
            {name + '.s' for name in modules}, 'missing checked boot code')
    log, report = results.split(start)
    log = log.splitlines()
    parts = [(out / (name + '.s')).read_bytes() for name in modules]
    report = start + report
    _work(contract, parts, report)
    work_file = work / 'boot.work'
    work_file.write_bytes(report)
    run(work, 'bash', kernel / 'check-effects.sh', work_file)
    annotation = f'\nsystem implements {contract}\n'.encode()
    for name in modules:
        path = src / (name + '.form')
        # As in the normal checked FIP link, only the quotation adapter
        # needs the profile annotation stripped. Never compile this copy.
        raw = path.read_bytes()
        require(raw.count(annotation) == 1, 'missing profile annotation')
        (q / path.name).write_bytes(raw.replace(annotation, b'\nsystem\n'))
    for line in profile.decode().splitlines():
        kind, name, *args = line.split()
        if kind in ('flow', 'law', 'cut'):
            claim = ('Law_' if kind == 'law' else 'Flow_') + name
            if kind == 'cut':
                claim += '_' + args[0]
            receipt = f'checked Arch{claim} by term'.encode()
            require(receipt in log, f'missing Form receipt: {claim}')
    # The assembly-set output keeps branch labels local to each unit.
    # Disambiguate only those labels when combining the checked sources
    # into one section for identical ELF/COFF layout and relocations.
    asm = b''.join(re.sub(rb'(?m)(^| )\.L(?=[0-9]+_)',
                          lambda m: m[1] + b'.L' + name.encode() + b'_', part)
                   for name, part in zip(modules, parts)) + tail
    (work / 'boot.s').write_bytes(asm)
    run(work, 'clang', '-target', 'x86_64-linux-gnu', '-c', 'boot.s', '-o', 'boot.o')
    run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-o', 'boot.elf', 'boot.o')
    elf = work / 'boot.elf'
    elf.chmod(0o600)  # Quotes only. Neither ELF belongs in a host execution path.
    image = elf.read_bytes()
    result = run(work, 'bash', q / 'machine/check.sh', root / 'form', 'linux', elf, ','.join(modules))
    require(f'Form: checked {rows} linked machine propositions'.encode() in result.splitlines(),
            'machine rows missing')
    require(elf.read_bytes() == image and work_file.read_bytes() == report and _inputs(root) == inputs,
            'compiler, work, evidence or ELF changed')
    return image, asm


def loader(root, work):
    """Lower actual Form modules once. Return checked RX bytes and their assembly."""
    # Section length cannot affect the RX region. Use a one-byte payload
    # for ELF quotation and require byte identity with the entire PE RX.
    (work / 'payload.bin').write_bytes(b'\0')
    elf, asm = _link(root, work, root / 'scripts/kernel', 'EfiProfile', PROFILE,
                     MODULES, DEPS, LINKED, DATA)
    return _text(elf), asm


def observer(root, work):
    """Return the same guarded /init as inert data for both disposable guests."""
    pin = '41b79c06003f92b19d37f73d6fe0de942e9a4e3a1381675e3fc1e95f17409af0'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'BootContract', pin,
                   ('BootEntry', 'BootProbe'), ('XpsWords', 'SleepLayout', 'BootPlans'), 173)
    require(digest(elf) == '700989320e4e81fb82ea0cc75f08f947df591773168a33fa510cc7b4820bc5b4',
            'unreviewed observer ELF')
    return elf


def mount_observer(root, work):
    """The statx adapter, data strings and syscall plans are part of the same ELF."""
    pin = 'f4593e02d70565a5020447e6d4f5e4188ebaa7f7d6bcc1d8e93eda0c30592a30'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'MountContract', pin,
                   ('MountEntry', 'MountProbe'), ('XpsWords', 'SleepLayout', 'MountPlans'), 340)
    require(digest(elf) == '82756046d7b9e428f212252add04b4219d88de81fb3b2d2aee01258e7bd62dee',
            'unreviewed mount probe ELF')
    return elf


def socket_observer(root, work):
    """Check the inert socket client once for both guests, including its send/receive adapters."""
    pin = '819342a71014fdd90e5f35480cc8a2b78b725b9fa45fc19a391b86e357f05dbb'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'SocketContract', pin,
                   ('SocketEntry', 'SocketProbe'), ('XpsWords', 'SleepLayout', 'SocketPlans'), 281)
    require(digest(elf) == '14c63a6cfac5ff07bf06449bf42edf8e66ef28e9cb16cfcf8242f7412ef491e5',
            'unreviewed socket probe ELF')
    return elf


def device_observer(root, work):
    """Return the machine-checked Device workload as inert bytes."""
    pin = 'ec0475047786bd97c9afbaa9937572e57edd7311a03316636d2f498a340cde26'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'DeviceContract', pin,
                   ('DeviceEntry', 'DeviceProbe'), ('XpsWords', 'SleepLayout', 'DevicePlans'), 221)
    require(digest(elf) == 'dc9efb317cbe972d6d61a8e789952a3750245f88fbd7a30f9124908fddb73aa6',
            'unreviewed device probe ELF')
    return elf


def notice_observer(root, work):
    """Return the machine-checked Notice workload as inert bytes."""
    pin = 'ffa1109e3963f88e6796bec18e51781a8346a5c8d6b84a54175d50bb4f8f8ec8'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'NoticeContract', pin,
                   ('NoticeEntry', 'NoticeProbe'), ('XpsWords', 'SleepLayout', 'NoticePlans'), 177)
    require(digest(elf) == '658af0b670a1b3d2b9a8a9b6464a2a178e1d19efdfd8e2b33557ce9ad77d3881',
            'unreviewed notice probe ELF')
    return elf


def tty_observer(root, work):
    """Check raw Linux console identity and exact output spans beside /dev/null."""
    pin = '7158758a3df95fb9867833ec25193584b7fb7a6c7bb000d84c766430fecba96f'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'TtyContract', pin,
                   ('TtyEntry', 'TtyProbe'), ('XpsWords', 'SleepLayout', 'TtyPlans'), 288)
    require(digest(elf) == '4349a1fe0dfd0e9641024f42438e0dff5b2136c985e5012cf62bdc0246c257ec',
            'unreviewed tty probe ELF')
    return elf


def lock_observer(root, work):
    """Exercise descriptor limits, page locks and invalidation."""
    pin = '0074958c77e9109a1264f2ca3780ed721b0066c7a7ddc9781d488f49c4812b38'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'LockContract', pin,
                   ('LockEntry', 'LockProbe'), ('XpsWords', 'SleepLayout', 'LockPlans'), 300)
    require(digest(elf) == '1879b4c2374d6059cb59c38e0be63860102158dec2efb2fe4bf0204b244f085d',
            'unreviewed lock probe ELF')
    return elf


def route_observer(root, work):
    """Return the checked netlink, notification, display, mount and evdev workload."""
    pin = '9c5b223a8ee5e9e6281fb25e61c41b5ce44977904d0b6554137975fbe7609fc9'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'RouteContract', pin,
                   ('RouteEntry', 'RouteProbe', 'WatchProbe', 'FrameProbe',
                    'MemberProbe', 'FileBindProbe', 'KeyProbe', 'AckProbe', 'FsProbe'),
                   ('XpsWords', 'SleepLayout', 'RoutePlans', 'WatchPlans', 'FramePlans',
                    'MemberPlans', 'FileBindPlans', 'KeyPlans', 'AckPlans', 'FsPlans'), 1942)
    require(digest(elf) == '18597c177917a796e3b65367e481f63804c0213bd757ff72570b4d3d2a58f4f7',
            'unreviewed route probe ELF')
    return elf


def group_observer(root, work):
    """Return the machine-checked Group workload as inert bytes."""
    pin = '7551920bab50581503d0c248e0ac6087dcf53bd3d2b3601b4608deed16745294'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'GroupContract', pin,
                   ('GroupEntry', 'GroupProbe'), ('XpsWords', 'SleepLayout', 'GroupPlans'), 513)
    require(digest(elf) == '80ec1fe44fc9ccfdc5855d4f1b411880294abbbf3863b08e3f1160dbbc49b578',
            'unreviewed group probe ELF')
    return elf


def _runtime_sources(directory):
    # Reuse DeviceEntry's registered code and effect tape, not a new raw
    # boundary. The compiler checks the specialized module with this probe.
    src = Path(__file__).resolve().parent
    entry = (src / 'DeviceEntry.form').read_bytes()
    annotation = b'\nsystem implements DeviceContract\n'
    require(entry.count(annotation) == 1, 'unexpected device adapter')
    (directory / 'RuntimeEntry.form').write_bytes(entry.replace(
        annotation, b'\nsystem implements RuntimeContract\n'))
    for name in ('RuntimeProbe', 'RuntimePlans', 'RuntimeContract', 'SleepLayout', 'XpsWords'):
        shutil.copyfile(src / (name + '.form'), directory / (name + '.form'))


def runtime_observer(root, work):
    """Guest-only UUID, filesystem and live tmpfs allocation checks."""
    sources = work / 'runtime'
    sources.mkdir()
    _runtime_sources(sources)
    pin = '619a202ef0b4739ab8746a99d83204352d956337e07a9d37533f2227b35a5811'
    elf, _ = _link(root, work, sources, 'RuntimeContract', pin,
                   ('RuntimeEntry', 'RuntimeProbe'), ('XpsWords', 'SleepLayout', 'RuntimePlans'), 331)
    require(digest(elf) == '5ad2b4b37c8e3c8bd55b4a849bb24c1b539e9359f8d7e60e84b6f70af201a507',
            'unreviewed runtime probe ELF')
    return elf


def supervisor(pkg):
    """Materialize exactly the normal builder's low 3 MiB supervisor, including zero BSS."""
    path = pkg / 'form-kernel.elf'
    image = path.read_bytes()
    boundaries = tuple(map(int, run(pkg, pkg / 'seal', data=image).split()))
    run(pkg, 'bash', pkg.parents[1] / 'scripts/kernel/check-link.sh', path)
    require(path.read_bytes() == image and unpack_from('<I', image, 24)[0] == 0x10000c,
            'changed supervisor or wrong Multiboot entry')
    return _flat_image(image, boundaries)


def _flat_image(image, boundaries):
    # Include the full memory extent, not just the small file-backed prefix.
    flat = bytearray(LOW_BYTES)
    end = LOW_BASE
    for slot, flags in enumerate((5, 4, 6), 1):
        kind, off, va, pa, size, mem, mode, align = unpack_from('<8I', image, 52 + 32 * slot)
        require(kind == 1 and va == pa == (end + 4095) & ~4095 and mode == flags and
                align == 4096 and 0 < size <= mem and off + size <= len(image) and
                pa + mem <= LOW_BASE + LOW_BYTES, 'supervisor cannot fit the reserved window')
        start = pa - LOW_BASE
        flat[start:start+size] = image[off:off+size]
        end = pa + mem
        if slot == 2:
            ro = pa
        elif slot == 3:
            require((ro, pa, end) == boundaries, 'disagree with Form seal')
    require(unpack_from('<3I', flat) == (0x1badb002, 3, 0xe4524ffb), 'missing Multiboot header')
    return bytes(flat)


def check_pe(image, text, bundle):
    _check_pe(image, text, bundle, RX_SIZE, RAW_SIZE, ADAPTER)


def _check_pe(image, text, bundle, rx_size, raw_size, adapter):
    """Exactly RX, immutable bundle and one non-executable DIR64 relocation block."""
    rx_file = (rx_size + 511) & ~511
    data_rva = 4096 + ((rx_size + 4095) & ~4095)
    data_file = 1024 + rx_file
    require(len(image) >= 1024 and image[:2] == b'MZ' and unpack_from('<I', image, 60) == (120,) and
            unpack_from('<4sHHIIIHH', image, 120) == (b'PE\0\0', 0x8664, 3, 0, 0, 0, 240, 0x22),
            'not the x64 PE twin')
    address = 0x140000000
    require(len(text) == rx_size and digest(text[:raw_size]) == adapter, 'unexpected EFI code')
    n = len(bundle) + 8
    size = (n + 511) & ~511
    reloc = data_rva + ((n + 4095) & ~4095)
    require(unpack_from('<H', image, 144) == (0x20b,) and
            unpack_from('<IIIIIQII', image, 148) ==
            (rx_file, size + 512, 0, 4096, 4096, address, 4096, 512) and
            unpack_from('<IIIHH', image, 200) == (reloc + 4096, 1024, 0, 10, 0x8160) and
            unpack_from('<II', image, 248) == (0, 16), 'unexpected EFI load geometry')
    require(image[256:384] == bytes(40) + pack('<II', reloc, 12) + bytes(80),
            'unexpected import, fixup or directory')
    code = (b'.text', rx_size, 4096, rx_file, 1024, 0x60000020)
    data = (b'.rodata', n, data_rva, size, data_file, 0x40000040)
    fixup = (b'.reloc', 12, reloc, 512, data_file + size, 0x42000040)
    for i, (name, used, rva, stored, pos, flags) in enumerate((code, data, fixup)):
        require(image[384+i*40:424+i*40] == pack('<8s4I12xI', name, used, rva, stored, pos, flags),
                f'unexpected PE section {name}')
    require(image[504:1024] == bytes(520) and image[1024:data_file] == text.ljust(rx_file, b'\xcc'),
            'different executable bytes')
    p = data_file + size
    require(image[data_file:data_file+8] == pack('<Q', address + data_rva + 8) and
            image[data_file+8:data_file+n] == bundle and not any(image[data_file+n:p]),
            'payload pointer or kernel bundle drift')
    require(image[p:] == pack('<IIHH', data_rva, 12, 0xa000, 0) + bytes(500),
            'extra or misplaced relocations')


def application(d, checked_loader, flat, initrd, *, expanded=None):
    require(len(flat) == LOW_BYTES and 0 < len(initrd) <= 64 << 20, 'invalid EFI payload length')
    text, asm = checked_loader
    # Both boot transports authenticate the exact carrier. A compressed
    # fixture must also match the independently generated newc bytes.
    # Only the checked earlySplit scans newc boundaries. Never search a
    # file's data for the Zstd magic or parse filenames on the host.
    compressed = (initrd.startswith(b'\x28\xb5\x2f\xfd') or
                  (initrd.startswith(b'070701') and expanded is not None))
    require(compressed == (expanded is not None), 'missing or unexpected expanded receipt')
    extra = bytes(40)
    if compressed:
        require(type(expanded) is bytes and 0 < len(expanded) <= 64 << 20, 'invalid expanded length')
        extra = pack('<Q', len(expanded)) + sha256(expanded).digest()
    bundle = pack('<QQ', len(initrd), 16 + LOW_BYTES + 72) + flat + sha256(initrd).digest() + extra
    image = _coff(d, asm, bundle)
    check_pe(image, text, bundle)
    return image


def _coff(d, asm, bundle):
    (d / 'boot.s').write_bytes(asm)
    (d / 'payload.bin').write_bytes(bundle)
    run(d, 'clang', '-target', 'x86_64-pc-win32', '-c', 'boot.s', '-o', 'boot.obj')
    run(d, 'lld-link', '/nodefaultlib', '/machine:x64', '/subsystem:efi_application',
        '/entry:_start', '/timestamp:0', '/section:.rodata,R', '/out:boot.efi', 'boot.obj')
    return (d / 'boot.efi').read_bytes()
