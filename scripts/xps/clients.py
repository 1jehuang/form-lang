"""Literal client receipts. Neither disassembly nor a software emulator is a proof."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import struct
import tempfile

from native import require
from scan import count_frame, native, quote, reject
from snapshot import dependencies


OS = {'_start': 0, 'fk_4_osScan': 17, 'fk_4_osCall': 22, 'receive': 28,
      'ready': 174, 'roundTrip': 325, 'relay': 854, 'rows': 4096, 'reply': 0xd000}
EFI = {'efi_main': 0, 'fk_3_readMap': 21, 'fk_3_show': 52, 'fk_0_replyPtr': 66,
       'fk_0_mapPtr': 74, 'fk_0_messagePtr': 82, 'cpuSignature': 90, 'decimal': 110,
       'report': 317, 'tableValid': 728, 'inspect': 1361, 'fk_4_clip': 1868,
       'fk_5_overlaps': 1889, 'mapSummary': 2056, 'form_page': 2944,
       'replyAddress': 4096, 'snapshot': 4136, 'message': 0x11028, 'banner': 0x12000}


def layout(elf, symbols, common, code):
    # This one ELF, not an ELF parser. Bind the actual load records to
    # the two quotations. A section table alone cannot establish entry,
    # executable mappings, size of BSS, or non-executable stack policy.
    require(len(common) == 3200 and common[1867] == 0xcc and common[3187:] == bytes(13)
            and len(code) == 1171, 'unexpected application spans or alignment')
    require(elf[:7] == b'\x7fELF\x02\x01\x01' and struct.unpack_from('<HHIQQ', elf, 16)
            == (2, 62, 1, 0x414000, 64) and struct.unpack_from('<HHH', elf, 52) == (64, 56, 6),
            'wrong OS image header or entry')
    records = [(0, 0x400000, 0x190, 0x190, 4), (0x1000, 0x401000, 3200, 3200, 5),
               (0x2000, 0x402000, 0x11025, 0x11025, 6), (0x14000, 0x414000, 1171, 1171, 5),
               (0x1000, 0x415000, 0, 0xc010, 6)]
    for i, (offset, address, size, mem, flags) in enumerate(records):
        require(struct.unpack_from('<II6Q', elf, 64+56*i) ==
                (1, flags, offset, address, address, size, mem, 4096), 'wrong OS load record')
    require(struct.unpack_from('<II6Q', elf, 64+56*5) == (0x6474e551, 6, 0, 0, 0, 0, 0, 16),
            'wrong OS stack contract')
    require(elf[0x1000:0x1c80] == common and elf[0x14000:0x14493] == code,
            'load bytes differ from checked code')
    for labels, base in ((OS, 0x414000), (EFI, 0x401000)):
        for name, off in labels.items():
            require(symbols.get(name) == base + off, f'unexpected address of {name}')


def receipt(tmp, name, target, symbol, data, expected, corruptions):
    dependencies(tmp, name)
    src = tmp / 'Client.form'
    frame = tmp / 'client.frame'

    def emit(body):
        return '\n'.join(['import ' + name, *quote(body),
            f'theorem linked : {target} raw0 := {symbol}Seal raw0 (xaReflex {symbol}Installed)', ''])

    src.write_text(emit(data))
    proc = native(tmp, '--proof-frame', src, frame)
    lines = proc.stdout.splitlines()[:-1]
    require(proc.returncode == 0 and all(f'checked {n} by term'.encode() in lines for n in expected),
            name + ' receipt failed: ' + proc.stdout[-250:].decode(errors='replace'))
    audit = count_frame(frame, lines)
    for offset in corruptions:
        altered = bytearray(data)
        altered[offset] ^= 1
        path = tmp / f'Wrong{offset}.form'
        path.write_text(emit(altered))
        reject(tmp, path, 'linked')
    return dict(audit, bytes=len(data), corruptions_rejected=len(corruptions))


def check(elf, symbols, common, code):
    layout(elf, symbols, common, code)
    for i in (24, 64+56+4, 64+3*56+8, 64+4*56+40, 64+5*56+4, 0x1000, 0x14000):
        copy = bytearray(elf)
        copy[i] ^= 1
        try:
            layout(copy, symbols, common, code)
        except ValueError:
            continue
        raise ValueError(f'accepted ELF header or installed byte drift at {i}')
    with tempfile.TemporaryDirectory(prefix='xps-clients-', dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        a, b = Path(work) / 'os', Path(work) / 'efi'
        a.mkdir()
        b.mkdir()
        with ThreadPoolExecutor(max_workers=2) as pool:
            os_proof = pool.submit(receipt, a, 'XpsOs', 'XROsImage', 'xr', code,
                ('xrABIResult', 'xrJumpPC', 'xrReceiveTargets', 'xrReceiveFlow', 'xrReceive_nextFlow',
                 'xrReadyTargets', 'xrReadyFlow', 'xrRoundTripTargets',
                 'xrRoundTripFlow', 'xrRoundTrip_closeFlow', 'xrRelayTargets',
                 'xrRelayFlow', 'xrReceiveTotal', 'xrReadyTotal', 'xrCloseOnce',
                 'xrOutput', 'xrTotal', 'xrWord', 'xrFraming', 'xrRelayTotal'),
                (8, 19, 0x84, 0xe6, 0x2ff, 0x43c, 0x463))
            efi_proof = pool.submit(receipt, b, 'XpsEfiImage', 'XFEfiImage', 'xf', common[:1867],
                ('xfABIResult', 'xfInspectPC', 'xfDecimalTargets', 'xfDecimalFlow',
                 'xfDecimal_skipFlow', 'xfDecimal_digitsFlow', 'xfReportTargets',
                 'xfReportFlow', 'xfReport_copyFlow', 'xfReport_fieldsFlow',
                 'xfTableValidTargets', 'xfTableValidFlow', 'xfTableValid_scanFlow',
                 'xfTableValid_readFlow', 'xfTableValid_updateFlow',
                 'xfTableValid_stepFlow', 'xfTableValid_nextFlow', 'xfInspectTargets',
                 'xfInspectFlow'),
                (9, 0x28, 0x45, 0x61, 0xea, 0x1d3, 0x4b6, 0x6c8, 0x73f))
        return dict(os=os_proof.result(), efi=efi_proof.result(), elf_corruptions_rejected=7)
