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


def frame_records(common, code):
    # The linked image proofs already constrain all bytes and instruction
    # boundaries. Independently gather every candidate MOV [RBP - disp],
    # including argument spills and the scanner's long displacements. No
    # disassembler or untrusted size is used to skip ahead in the stream.
    records = bytearray()
    for stream, cuts in ((code, (28, 174, 325, 854, 1171)),
                         (common, (110, 317, 728, 1361, 1867)),
                         (common, (1889, 2056, 2937))):
        for lo, hi in zip(cuts, cuts[1:]):
            length = 11 if stream[lo+5] == 0x81 else 8
            records.extend(stream[lo:lo+length])
            offsets = set()
            for i in range(lo, hi-2):
                rex, op, modrm = stream[i:i+3]
                if (rex not in (0x48, 0x4c) or op not in (0x89, 0x8b) or
                        modrm & 0xc7 not in (0x45, 0x85)):
                    continue
                end = i + (4 if modrm < 0x80 else 7)
                require(end <= hi, 'truncated home displacement')
                offset = -int.from_bytes(stream[i+3:end], 'little', signed=True)
                require(0 < offset < 256 and not offset % 8, 'invalid stack home')
                offsets.add(offset)
            require(offsets and offsets == set(range(8, max(offsets)+1, 8)), 'unexpected home set')
            records.append(max(offsets))
    return bytes(records)


def checked(tmp, src, expected, last='linked'):
    frame = src.with_suffix('.frame')
    proc = native(tmp, '--proof-frame', src, frame)
    lines = proc.stdout.splitlines()[:-1]
    require(proc.returncode == 0 and all(f'checked {n} by term'.encode() in lines for n in expected),
            src.name + ' receipt failed: ' + proc.stdout[-250:].decode(errors='replace'))
    return count_frame(frame, lines, last)


def arithmetic(tmp):
    # Both the seed and the entry use precisely XpsPlaces.XDSeed. The
    # independent root keeps unrolled powers out of the caller receipt.
    dependencies(tmp, 'XpsSeed')
    audit = checked(tmp, tmp / 'XpsSeed.form', ('xdAt19', 'xdModulus', 'xdAbove', 'xdBelow'), 'xdSeed')
    bad = tmp / 'WrongPlace.form'
    bad.write_text('import XpsSeed\n'
                   'theorem wrongPlace (d : XShift) (law : XDouble d) : XDPlace (xcTen19 d) 19 :=\n'
                   '  XDSeed_place d (xdSeed d law)\n')
    reject(tmp, bad, 'wrongPlace')
    return dict(audit, wrong_place_rejected=True)


def machine(tmp):
    # XPSetup is the shared certificate type consumed by xpEfiTotal.
    dependencies(tmp, 'XpsInstall')
    audit = checked(tmp, tmp / 'XpsInstall.form',
                    ('xwPlain', 'xwCarry', 'xwWeight', 'xwMinus', 'xwBit', 'xwHigh',
                     'xwRefine', 'xlImageSize', 'xlEfi'), 'xpInstall')
    bad = tmp / 'WrongShift.form'
    bad.write_text('import XpsMachineOps\n'
                   'theorem wrongShift (d : XShift) (law : XDouble d) (shr : XABin) (op : XWRight d shr)\n'
                   '    (w q r : Count) (hw : SXWord d w) (split : DivRem w (xBase32 d) q r) :\n'
                   '    EqN (shr w 31) q := xwHigh d law shr op w q r hw split\n')
    reject(tmp, bad, 'wrongShift')
    return dict(audit, wrong_shift_rejected=True)


def addresses(tmp, common, code):
    # Quote the PC as well as every byte of each RIP-relative MOV/LEA.
    # In particular do not truncate either large PE displacement to 16 bits.
    dependencies(tmp, 'XpsSites')
    records = b''.join(struct.pack('<H', pc) + stream[pc:pc+7]
                       for stream, sites in ((common, (66, 74, 82, 362)), (code, (337, 862, 964)))
                       for pc in sites)

    def emit(data):
        return '\n'.join(['import XpsSites', *quote(data),
            'theorem linked : XLLinked raw0 := xlSeal raw0 (xaReflex xlSites)', ''])

    src = tmp / 'Locations.form'
    src.write_text(emit(records))
    audit = checked(tmp, src, ('xlRadix', 'xlUnit', 'xlCap', 'xlRoom', 'xlCellPC', 'xlMapPC',
                               'xlMessagePC', 'xlBannerPC', 'xlEventPC', 'xlLengthPC', 'xlRowsPC',
                               'xlRecord', 'xlImageSize', 'xlMessage', 'xlMapped', 'xlElfEnd',
                               'xlLinux', 'xlTarget', 'xlAt', 'xlSeal'))
    for offset in (2*9+7, 6*9):  # high byte of message displacement, PC of rows LEA
        changed = bytearray(records)
        changed[offset] ^= 1
        bad = tmp / 'WrongAddress.form'
        bad.write_text(emit(changed))
        reject(tmp, bad, 'linked')
    return dict(audit, sites=len(records)//9, corruptions_rejected=2)


def frames(tmp, records):
    dependencies(tmp, 'XpsFrames')

    def emit(data):
        return '\n'.join(['import XpsFrames', *quote(data),
            'theorem linked : XSStackImage raw0 := xsSeal raw0 (xaReflex xsRecords)', ''])

    src = tmp / 'Stack.form'
    src.write_text(emit(records))
    audit = checked(tmp, src, ('xsAligned', 'xsFifthSlot', 'xsServiceAlign', 'xsEntryAlign',
                               'xsMapCost', 'xsLinuxBytes', 'xsProbeBytes', 'xsLocal', 'xsSeal'))
    for offset in (7, -1):  # receive allocation, last scanner home
        changed = bytearray(records)
        changed[offset] ^= 8
        bad = tmp / 'WrongFrame.form'
        bad.write_text(emit(changed))
        reject(tmp, bad, 'linked')
    return dict(audit, homes_checked=10, os_stack_bytes=352, efi_stack_bytes=456,
                corruptions_rejected=2)


def receipt(tmp, name, target, symbol, data, expected, corruptions, banner=None):
    dependencies(tmp, name)
    src = tmp / 'Client.form'
    seal = f'theorem linked : {target} raw0 := {symbol}Seal raw0 (xaReflex {symbol}Installed)'

    def label(data):
        return [*quote(data, 'label'), 'theorem bannerLinked : SXSame (sxCat xmBanner (xa1 0)) label0 '
                ':= xaReflex (sxCat xmBanner (xa1 0))']

    extra = [] if banner is None else label(banner)
    src.write_text('\n'.join(['import ' + name, *quote(data), *extra, seal, '']))
    audit = checked(tmp, src, expected)
    # The negative controls need only the same seal and image, not a
    # recheck of both complete application proofs for each flipped bit.
    image = 'XpsOsImage' if symbol == 'xr' else 'XpsEfiImage'
    for offset in corruptions:
        altered = bytearray(data)
        altered[offset] ^= 1
        path = tmp / f'Wrong{offset}.form'
        path.write_text('\n'.join(['import ' + image, *quote(altered), seal, '']))
        reject(tmp, path, 'linked')
    if banner is not None:
        for offset in (0, -1):
            changed = bytearray(banner)
            changed[offset] ^= 1
            path = tmp / 'WrongBanner.form'
            path.write_text('\n'.join(['import XpsBanner', *label(changed), '']))
            reject(tmp, path, 'bannerLinked')
        # The bytes still match. A proof that turns an error or warning
        # into success must fail at the service continuation itself.
        body = (tmp / 'XpsMapReply.form').read_text()
        run, cut, proof = body.partition('theorem xpFinishTotal ')
        require(cut and run.count('(ret status)') == 1, 'missing map error branch')
        path = tmp / 'WrongStatus.form'
        path.write_text(run.replace('(ret status)', '(ret 0)') + cut + proof)
        reject(tmp, path, 'xpFinishTotal')
        audit.update(banner_bytes=len(banner), banner_corruptions_rejected=2,
                     wrong_status_rejected=True)
    return dict(audit, bytes=len(data), corruptions_rejected=len(corruptions))


def check(elf, symbols, common, code, banner):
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
        root = Path(work)
        for name in ('os', 'efi', 'frames', 'seed', 'machine', 'sites'):
            (root / name).mkdir()
        with ThreadPoolExecutor(max_workers=3) as pool:
            sites = pool.submit(addresses, root / 'sites', common, code)
            os_proof = pool.submit(receipt, root / 'os', 'XpsLoadedOs', 'XROsImage', 'xr', code,
                ('xrABIResult', 'xrJumpPC', 'xrReceiveTargets', 'xrReceiveFlow', 'xrReceive_nextFlow',
                 'xrReadyTargets', 'xrReadyFlow', 'xrRoundTripTargets',
                 'xrRoundTripFlow', 'xrRoundTrip_closeFlow', 'xrRelayTargets',
                 'xrRelayFlow', 'xrReceiveTotal', 'xrReadyTotal', 'xrCloseOnce',
                 'xrOutput', 'xrTotal', 'xrWord', 'xrFraming', 'xrRelayTotal',
                 'xlLinux', 'xrLoaded'),
                (8, 19, 0x84, 0xe6, 0x2ff, 0x43c, 0x463))
            efi_proof = pool.submit(receipt, root / 'efi', 'XpsEfi', 'XFEfiImage', 'xf', common[:1867],
                ('xfABIResult', 'xfInspectPC', 'xfDecimalTargets', 'xfDecimalFlow',
                 'xfDecimal_skipFlow', 'xfDecimal_digitsFlow', 'xfReportTargets',
                 'xfReportFlow', 'xfReport_copyFlow', 'xfReport_fieldsFlow',
                 'xfTableValidTargets', 'xfTableValidFlow', 'xfTableValid_scanFlow',
                 'xfTableValid_readFlow', 'xfTableValid_updateFlow',
                 'xfTableValid_stepFlow', 'xfTableValid_nextFlow', 'xfInspectTargets',
                 'xfInspectFlow', 'xfBits', 'xfCrcTotal', 'xfLimit', 'xfGuards', 'xfConfirm',
                 'xfTableTotal', 'xdDigits', 'xdSkip', 'xdNumberTotal', 'xmLiteral', 'xmStart',
                 'xmFieldsTotal', 'xmReportTotal', 'xpQuotient', 'xpResult', 'xpFinishTotal',
                 'xpPrepareTotal', 'xpRequestTotal', 'xpSystemNat', 'xpBootNat', 'xpLookup',
                 'xpResolveTotal', 'xpInstruction', 'xpInspectTotal', 'xpLink', 'xpEfiTotal',
                 'bannerLinked'),
                (9, 0x28, 0x45, 0x61, 0xea, 0x1d3, 0x4b6, 0x6c8, 0x73f), banner)
            stack = pool.submit(frames, root / 'frames', frame_records(common, code))
            seed = pool.submit(arithmetic, root / 'seed')
            ops = pool.submit(machine, root / 'machine')
        return dict(os=os_proof.result(), efi=efi_proof.result(), stack=stack.result(),
                    decimal=seed.result(), addresses=sites.result(), machine=ops.result(),
                    elf_corruptions_rejected=7)
