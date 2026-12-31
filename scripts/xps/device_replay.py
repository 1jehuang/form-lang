"""Read the reference XPS's public device metadata, replay it in Form KVM.

A checked byte-level driver test, not device assignment, RF or boot approval.
No radio, input, disk or physical address resource is opened for I/O.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
from struct import pack, unpack_from
import tempfile

if __package__:
    from . import platform_io
    from .guest_build import ROOT, run
else:
    import platform_io
    from guest_build import ROOT, run

PCI = Path('/sys/bus/pci/devices/0000:00:14.3')
FW = Path('/usr/lib/firmware/intel/iwlwifi/iwlwifi-sc-a0-wh-b0-c107.ucode.zst')
COMPRESSED = '1ce64baf5223ce70ec0ea928012f17b3c7c6de7dc66764aaced821aa7537e213'
IMAGE = 'c698043b387d08614bbc0c8c7ecd311f92c517e1fd9c14e5afaadff2537b686a'
HID = 'b24132647b8e3f434ec8d7167e094851b2c711df5f803e3ab2ba6887cf48498c'
VERSION = '107.1b444747.0 sc-a0-wh-b0-c107'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def pinned(data, length, digest, name):
    require(len(data) == length and sha256(data).hexdigest() == digest,
            f'unreviewed {name} (no hardware access will be attempted)')
    return data


def observe(work):
    # The firmware ID is a Linux observation. Do not touch resource0, debugfs,
    # efivars, evdev, hidraw, network configuration or any network identifiers.
    dmi = Path('/sys/class/dmi/id')
    require((dmi / 'product_name').read_text().strip() == 'XPS 14 DA14260' and
            (dmi / 'sys_vendor').read_text().strip() == 'Dell Inc.', 'different platform')
    require((PCI / 'driver').resolve(strict=True).name == 'iwlwifi' and
            (PCI / 'net/wlan0').is_dir() and Path('/sys/module/iwlmld').is_dir(),
            'expected Linux ownership of the SC function')
    fields = dict(line.split(': ', 1) for line in
                  run(work, '/usr/bin/ethtool', '-i', 'wlan0').decode().splitlines() if ': ' in line)
    require((fields.get('driver'), fields.get('bus-info'), fields.get('firmware-version')) ==
            ('iwlwifi', PCI.name, VERSION), 'wrong active radio/firmware')
    require([p.name for p in (PCI / 'iommu_group/devices').iterdir()] == [PCI.name] and
            len(list((PCI / 'msi_irqs').iterdir())) == 16, 'unexpected group or vectors')
    iommu = PCI / 'iommu/intel-iommu'
    require((iommu / 'version').read_text().strip() == '7:1', 'unreviewed VT-d version')
    caps = [int((iommu / name).read_text(), 16) for name in ('cap', 'ecap')]
    start, end, flags = [int(x, 16) for x in (PCI / 'resource').read_text().splitlines()[0].split()]
    with (PCI / 'config').open('rb', buffering=0) as stream:
        config = stream.read(64)
    require(len(config) == 64 and end-start+1 == 16384 and flags & 0x200,
            'need an assigned 16 KiB memory BAR and readable PCI header')
    descriptors = list(Path('/sys/bus/hid/devices').glob('0018:06CB:D01D.*/report_descriptor'))
    require(len(descriptors) == 1, 'expected one I2C touchpad descriptor')
    pad = pinned(descriptors[0].read_bytes(), 853, HID, 'Synaptics report descriptor')
    # In the 128-byte board record, fields after BAR length are simulated:
    # representative SC-A0 / WH-B0 CSR fields matching the Linux firmware
    # name, synthetic IOVA/STEP/clock flags and initial owner generation.
    board = config + pack('<3Q2I4Q', 0xa3, start, 16384, 0x480, 0x113100, 0x2000000, 0, 0, 1)
    return board + pack('<3Q', 0x71, *caps), pad


def tlvs(blob, start, end):
    while start < end:
        require(end - start >= 8, 'short reference header')
        kind, size = unpack_from('<II', blob, start)
        offset = start + 8
        start = offset + ((size + 3) & ~3)
        require(start <= end, 'short reference data')
        yield kind, offset, size


def reference(blob):
    """Independent oracle for a pinned blob. Never decode unapproved input."""
    pinned(blob, 2138140, IMAGE, 'SC firmware')
    parts = list(tlvs(blob, 88, len(blob)))
    def single(tag):
        item, = [(offset, size) for kind, offset, size in parts if kind == tag]
        return item
    iml, versions, pnvm = single(52), single(48), single(74)
    pos, size = versions
    pairs = [unpack_from('<HH', blob, off) for off in range(pos, pos+size, 4)]
    require(size == 968 and [ver for key, ver in pairs if key == 0x198] == [1],
            'need TX_ANT_CONFIGURATION_CMD v1, notification version zero')
    caps = [unpack_from('<II', blob, off) for kind, off, n in parts if kind == 30 and n == 8]
    words = [flags for index, flags in caps if index == 1]
    required = (1 << (57 - 32)) | 1
    require(len(caps) == sum(kind == 30 for kind, _, _ in parts) and len(words) == 1 and
            words[0] & required == required, 'need fragmented PNVM and FW reset handshake')
    runs = [[]]
    for kind, off, size in parts:
        if kind != 19:
            continue
        if unpack_from('<I', blob, off)[0] in (0xffffcccc, 0xaaaabbbb):
            runs.append([])
        else:
            runs[-1].append((off+4, size-4))
    lengths = [len(r) for r in runs]
    require(lengths == [29, 20, 24], 'wrong runtime section runs')
    directory = pack('<8Q', *lengths, *iml, *versions, pnvm[0])
    directory += b''.join(pack('<QQ', off, size) for r in runs for off, size in r)
    nested = list(tlvs(blob, pnvm[0], sum(pnvm)))
    require([t for t, _, _ in nested] == [64, 58, 62, 19, 19] * 8, 'unexpected PNVM structure')
    rows = []
    for i in range(0, len(nested), 5):
        sku = nested[i][1]
        (_, a, na), (_, b, nb) = nested[i+3:i+5]
        rows.append(pack('<5I', sku, a+4, na-4, b+4, nb-4))
    sku, sku_len = single(23)
    cal, cal_len = single(22)
    require(sku_len == 4 and cal_len == 12 and unpack_from('<I', blob, cal)[0] == 0,
            'missing regular PHY calibration')
    return directory + b''.join(rows) + blob[sku:sku+4] + blob[cal+4:cal+12]


def replay(work):
    before, pad = observe(work)
    packed = pinned(FW.read_bytes(), 749122, COMPRESSED, 'compressed firmware')
    image = run(work, '/usr/bin/zstd', '-qdc', data=packed)
    expected = reference(image)
    program = platform_io.replay(ROOT, work)
    binary = work / 'vectors.elf'
    require(binary.read_bytes() == program, 'replay executable changed')
    runner = ROOT / '.lake/serverless/form-kernel'
    # No firmware file in the checkout or the archive on disk. Snapshot stdin,
    # one in-memory run, no volume, no peripherals, no network grant.
    result = run(work, runner, '--kvm', '--cpus', '1', '--memory', '512', '--stdin',
                 '--wall-ms', '30000', '--output-bytes', '256', '--elf', '/probe',
                 binary, '--', '/probe', data=before+expected+image+pad, timeout=45)
    require(result == b'XPS snapshot=0000000000000000\nFORM CONTROL DONE\n',
            f'guest replay did not pass: {result[:128]!r}')
    require(observe(work) == (before, pad), 'device snapshot changed')
    return {'qualification': 'real read-only inputs, simulated device events in Form KVM',
            'pci': '0000:00:14.3 8086:e440 8086:4110', 'firmware': VERSION,
            'firmware_sha256': IMAGE, 'driver_rx_sha256': platform_io.RX,
            'lmac': 29, 'umac': 20, 'paging': 24, 'command_versions': 242,
            'pnvm_skus': 8, 'descriptor_bytes': len(pad), 'host_owner': 'iwlwifi',
            'synaptics': {'descriptor_sha256': HID, 'input_mode_write': 3,
                          'transport': 'private LPSS page, simulated IRQs and contacts',
                          'mode_readback': True,
                          'mode_readback_source': 'simulated GET_REPORT: 04 00 04 03',
                          'physical_input': False},
            'legacy_vtd': {'cold_control': 'synthetic, no command grant',
                           'sc_snapshot_refused': True, 'translation_enabled': False},
            'loads_per_sku': 2, 'simulated_irqs_per_sku': 16, 'simulated_init_complete': True,
            'simulated_nvm_reply': 'v5, synthetic profiles only',
            'simulated_shutdown': 'FW reset, mask and sync, RFH idle, APM stop (synthetic)',
            'neutral_antenna_and_filters': 'probe only, synthetic zero filters on both loads',
            'runtime_antenna': {'command': 'TX_ANT_CONFIGURATION_CMD v1',
                                'tx_mask': 1, 'rx_mask': 3, 'synthetic_nvm': True,
                                'transport_reclaimed': True, 'radio_traffic': False},
            'guest_aperture': {'backing': 'private RAM, not BAR0', 'bytes': 16384,
                               'identity_pairs_per_sku': 10, 'power_actions_per_sku': 40,
                               'startup_batches_per_sku': 28, 'startup_gp_samples_per_sku': 28,
                               'startup_irq_pairs_per_sku': 14, 'reset_steps_per_sku': 12,
                               'mask_readbacks_per_sku': 4, 'rfh_status_reads_per_sku': 4,
                               'apm_gp_reads_per_sku': 10, 'apm_gp_writes_per_sku': 6},
            'live_mmio': False, 'live_dma': False, 'radio_started': False, 'physical_boot': False}


def main():
    require(os.geteuid() != 0 and os.getuid() != 0, 'run as an ordinary user')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        print(json.dumps(replay(Path(tmp).resolve()), indent=2))


if __name__ == '__main__':
    main()
