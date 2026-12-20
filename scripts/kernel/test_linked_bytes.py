"""Run from repo root after building public artifacts. Never execute a candidate."""
import hashlib
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest

CHECK = Path('scripts/kernel/machine/check.sh')
LINUX = Path('.lake/serverless/CloseProbe')
KERNEL = LINUX.with_name('form-kernel.elf')
COUNT = 'linked machine propositions'
PROOF = 'machine proof rejected:'


def locate(path, symbol):
    """Return file offset and PT_LOAD flags offset for a file-backed symbol."""
    rows = subprocess.check_output(['nm', '-n', path], text=True).splitlines()
    addr, = [int(row.split()[0], 16) for row in rows if row.endswith(' ' + symbol)]
    data = path.read_bytes()
    small = data[4] == 1
    header = 52 if small else 64
    stride, count = struct.unpack_from('<HH', data, header - 10)
    for p in range(header, header + count * stride, stride):
        if small:
            kind, off, va, _, size = struct.unpack_from('<5I', data, p)
        else:
            kind, _, off, va, _, size = struct.unpack_from('<II4Q', data, p)
        if kind == 1 and va <= addr < va + size:
            return off + addr - va, p + (24 if small else 4)
    raise AssertionError(symbol)


class LinkedBytes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def check_mutations(self, cases, *, unique=True):
        for src in CHECK.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)

        def check(root):
            return subprocess.run(['./form', '--check', self.work / (root + '.form')],
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        for root, source, old, new, theorem in cases:
            with self.subTest(root=root):
                path = self.work / (source + '.form')
                original = path.read_text()
                if unique:
                    self.assertEqual(original.count(old), 1)
                else:
                    self.assertIn(old, original)
                good = check(root)
                self.assertEqual(good.returncode, 0, good.stdout)
                try:
                    path.write_text(original.replace(old, new, 1))
                    bad = check(root)
                    self.assertNotEqual(bad.returncode, 0, bad.stdout)
                    self.assertIn(f'declaration {theorem} failed type checking', bad.stdout)
                finally:
                    path.write_text(original)

    def test_whole_application(self):
        # The right launch, returned untouched, is a well-typed proof.
        # It is not a run from the loaded image. Check the consumer type.
        script = self.staged_checker()
        quote = script.parent / 'QuoteEntry.awk'
        text = quote.read_text()
        before = '" -> MWLinked " args " := mwVerified " args'
        after = '" -> CLaunched " args " := fun (h : CLaunched " args ") => h"'
        self.assertEqual(text.count(before), 1)
        quote.write_text(text.replace(before, after))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration boundBegun failed', log)

    def test_whole_execution(self):
        self.check_mutations([
            ('WholeLeaves', 'WholeLeaves', 'eq p q P', 'eq p p P', 'mwFirst'),
            ('WholeUnion', 'WholeUnion', 'k noS noT', 'k noS noS', 'mwJoin'),
            ('WholeFind', 'WholeFind', 'b fin (addr a)', 'b fin (addr b)', 'mwLayout'),
            ('WholeLoad', 'WholeLoad', '=> h r b', '=> h r l', 'mwSeparate'),
            ('WholeCover', 'WholeCover', 'win left grow front', 'win left grow body', 'mwCover'),
            ('WholePrefix', 'WholePrefix', 'cTapeSetup (mwAtLeaf a b)', 'cTapeSetup (mwAtLeaf b a)', 'mwAtSetup'),
            ('WholeRestrict', 'WholeRestrict', 'whole bp sp ax', 'whole sp bp ax', 'mwRestrict'),
            ('WholePhoto', 'WholePhoto', 'nContrast s (gPrint batch)', 'nContrast s s', 'mwPhoto'),
            ('WholeProceed', 'WholeProceed', 'arg (addr start) s boot', '(inc arg) (addr start) s boot', 'mwThen'),
            ('WholeAperture', 'WholeAperture', 'use a b prefix link', 'use b a prefix link', 'mwAperture'),
        ])

    def test_path_extension(self):
        self.check_mutations([
            ('ExtendEmpty', 'ExtendEmpty', 'seed v l s) ep reg', 'seed v l s) reg ep', 'eEmpty'),
            ('ExtendEmpty', 'ExtendEmpty', '=> base j) st', '=> base (xMore j)) st', 'eStop'),
            ('ExtendAppend', 'ExtendAppend', 'move a i x w end u (kAppend W xs extra)',
             'move a i x w end u (kAppend W extra xs)', 'eAppend'),
            ('ExtendRestart', 'ExtendRestart', 'accept w end u extra suffix ended ready',
             'accept w end u extra suffix ended regular', 'eRestart'),
            ('AskSweep', 'AskSweep', 'ih e o (kRun W M p x)', 'ih e o x', 'aScan'),
            ('AskSweep', 'AskSweep', 'deny pc b n e o p allow why offer reason no',
             'deny pc b n e o p why allow offer reason no', 'aScan'),
            ('ExtendBoost', 'ExtendBoost', 'KPhysical W M cpu early s mid first :=',
             'KPhysical W M cpu early s mid h :=', 'eOrigin'),
            ('ExtendBoost', 'ExtendBoost', 'policy e xId mid v i u xs path;',
             'policy e xId mid v i mid xs path;', 'eBoost'),
        ])

    def test_byte_memory(self):
        self.check_mutations([
            ('ByteMatch', 'ByteCell', 'eq a q XByte c', 'eq a a XByte c', 'bmMiss'),
            ('ByteReload', 'ByteOperations', 'cut v b07', 'cut v b06', 'bmBack8'),
            ('ByteReload', 'ByteOperations', 'bmPush4 W eq inc cut m a v q', 'bmPush2 W eq inc cut m a v q', 'bmBack4'),
            ('ByteRead', 'ByteOperations', 'b00 (m (bmAt7 W inc a))', 'b00 (m (bmAt6 W inc a))', 'bmSame'),
            ('ByteBX', 'ByteState', 'cut v j', 'cut v b00', 'bmBX'),
            ('ByteBX', 'ByteState', 'bmTag tag r', 'bmTag tag tag', 'bmFlags'),
            ('ByteResponses', 'ByteState', 'bmJoin W (bmRam W m)', 'bmJoin W (bmIO W m)', 'bmPutRam'),
            ('ByteResponses', 'ByteDevice', 'bmResponse W m (out m p v)',
             'bmJoin W (out m p v) (bmRegs W m) (bmIO W m)', 'bmOutRam'),
            ('ByteStart', 'BytePort', 'entrySetup small', 'entrySetup big', 'bmUpSetup'),
            ('ByteBanned', 'BytePort', 'P pc n z d', 'P n n z d', 'bmNoPort'),
        ])

    def test_byte_specialization(self):
        # Neither an I/O-backed fetch nor dropping the new run budget
        # is the specialization of the proved boot and history contract.
        self.check_mutations([
            ('ByteApply', 'BytePlan', 'let byte := bmRam W;', 'let byte := bmIO W;', 'bmSpecialize'),
            ('WholeProceed', 'ByteIssued', '(addr start) s k', '(addr start) s (xMore k)', 'mwThen'),
        ])

    def test_stable_observations(self):
        self.check_mutations([
            ('AskAnswer', 'AskDevice', 'AStable Z -> AQuestion', 'AQuestion', 'aQuestions'),
            ('AskAnswer', 'AskAnswer', 'deny (yes ok)', 'deny (yes deny)', 'aQuestions'),
            ('AskOffers', 'AskOffers', 'window) m bp sp Z yes', 'window) m sp bp Z yes', 'aOffers'),
            ('AskOffers', 'AskOffers', 'ask e y g check m bp sp', 'ask e y g check m sp bp', 'aOffers'),
            ('AskSweep', 'AskSweep', 'move a u x z last t', 'move e u x z last t', 'aScan'),
            ('AskOpening', 'AskOpening', 'finish z last t h', 'finish z last s h', 'aOpening'),
            ('AskContinue', 'AskContinue', 'all w end u (kAppend W h extra)',
             'all w end u (kAppend W extra h)', 'aContinuing'),
            ('AskContinue', 'AskBranch', 'reach w end u (kAppend W h extra)',
             'reach w end u extra', 'aContinuing'),
            ('AskRecover', 'AskRecover', '(reach mid prefix) k reg finite scan every)',
             '(reach mid prefix) (xMore k) reg finite scan every)', 'aRecover'),
            ('AskRestore', 'AskRestore', 'use mid prefix z last t h boot',
             'use mid h z last t h boot', 'aRestore'),
        ])

    def test_concrete_ingress(self):
        self.check_mutations([
            ('InStart', 'InStart', 'both top home', 'both top top', 'iStart'),
            ('InBanner', 'InBanner', 'next m bp sp z', 'next m sp bp z', 'iBanner'),
            ('InPuts', 'InPuts', 'sp z arg z', 'sp z z z', 'iPuts'),
            ('InShow', 'InShow', 'hSecond W M e bp', 'hFirst W M e bp', 'iShow'),
            ('InShow', 'InShow', 'm p (addr hpLine)', 'm p (addr hpShow)', 'iShow'),
            ('InStatus', 'InStatus', '(hPtr W M e) welcome', '(hMsg W M e) welcome', 'iStatus'),
            ('InSent', 'InSent', 'next e (iText W M e m)', 'next e m', 'iSent'),
            ('InFocus', 'InFocus', '=> focus r y', '=> focus r x', 'iRight'),
        ])

    def test_resolved_steps(self):
        self.check_mutations([
            ('RelAdvance', 'RelAdvance', 'plus i j l n b00', 'plus i j l b00 b00', 'raAdvance'),
            ('RelTarget', 'RelTarget', 'plus i j l a b c d', 'plus i j l a b c c', 'raTarget'),
            ('RelTaken', 'RelTaken', 'kAdd W M e base', 'kAdd W M e (kLit W M e pc)', 'raBranch'),
            ('RelSearch', 'RelSearch', 'use q (fHere a b i o', 'use q (fHere a b o i', 'raSearchOne'),
            ('RelScope', 'RelScope', '=> right m', '=> left m', 'raExact'),
            ('RelVisit', 'RelVisit', 'done p (fun', 'done (kPlain W M e n i) (fun', 'raVisit'),
            ('RelStep', 'RelStep', 'xVisit W pc b n rest', 'xVisit W n b pc rest', 'raChange'),
            ('RelPath', 'RelPath', 'fSeed W M addr other', 'fSeed W M addr rows', 'raTransfer'),
        ])

    def test_literal_destinations(self):
        # Keep every actual displacement, DReady proof and PC unchanged.
        # Moving only the absolute address by one must fail in Form.
        script = self.staged_checker()
        quote = script.parent / 'QuoteReloc.awk'
        saved = quote.read_text()
        self.assertEqual(saved.count('le32(target)'), 1)
        quote.write_text(saved.replace('le32(target)', 'le32(target+1)'))
        log = self.check(LINUX, script=script, error=PROOF)
        self.assertRegex(log, r'declaration Shift[0-9]+ failed type checking')
        quote.write_text(saved)

        # Removing just the branch record cannot quietly turn it into
        # a valid unchanged subtree. No old proof needs to be removed.
        rows = script.parent / 'QuoteRows.awk'
        text = rows.read_text()
        line = 'fixup(start,pc,"xDrop","xDrop","fNone"'
        self.assertEqual(text.count(line), 1)
        rows.write_text(text.replace(line, '# ' + line))
        self.check(LINUX, script=script, error='missing or unexpected relocation')
        rows.write_text(text)

        # A well-typed identity on the first paired leaf is not the file
        # judgment. Reject a missing application even with valid bundles.
        consumer = script.parent / 'RelImage.awk'
        text = consumer.read_text()
        end = 'END { if (failed) exit 1; release() }'
        self.assertEqual(text.count(end), 1)
        consumer.write_text(text.replace(end, ''))
        self.check(LINUX, script=script, error='incomplete machine evidence: relocation totals')

    def test_segment_copy(self):
        self.check_mutations([
            ('InstallNext', 'InstallMap', 'bmSet W eq m p a', 'bmSet W eq m (inc p) a', 'rxMore'),
            ('InstallNext', 'InstallMap', 'k (inc p) (bmSet W eq m p a)', 'k (inc p) m', 'rxMore'),
            ('InstallIssued', 'InstallIssued', 'plain (RXOut u R) plain', 'paid (RXOut u R) plain', 'rxIssued'),
            ('InstallNext', 'InstallMap', 'k (inc p) (rxBefore W prior p)', 'k (inc p) prior', 'rxMore'),
            ('InstallProject', 'InstallProject', 'nPair s t', 'nPair t s', 'rxPair'),
            ('InstallRAM', 'InstallRAM', 'p old) reg io', 'p old) reg old', 'rxWritten'),
            ('InstallFrame', 'InstallMap', 't p m q) (m q)', 't p m q) (m p)', 'rxUntouched'),
            ('InstallSplit', 'InstallSplit', '=> ih (inc x)', '=> ih x', 'rxEnd'),
        ])

    def test_segment_placement(self):
        # Quote this ELF and its complete row partition once. Save only
        # the inputs to independent Form checks, not an approval or log.
        script = self.staged_checker()
        quote, boundary, _ = script.read_text().partition('\nprove() {')
        self.assertTrue(boundary)
        script.write_text(quote + 'cp "$work"/{Slabs,Slices,Positioned,Backing,Sort0001,Sequence,Installed,Guarded,Origins}.form "$src/"\n')
        subprocess.run(['bash', script, './form', 'kernel', KERNEL], check=True)
        self.check_mutations([
            ('Slabs', 'Slabs', '(rxCat unit1 unit2) rxNone :=', '(rxCat unit2 unit1) rxNone :=', 'HeadChain'),
            ('Backing', 'Backing', 'rawText nLinkedSlots :=', 'rawText strip1 :=', 'nativeBacking'),
            ('Backing', 'Backing', 'rawText pcSetup (rxPrefix elfBootCall)',
             'rawText pcSetup (rxPrefix elfBootTarget)', 'setupBacking'),
            ('Installed', 'Installed', 'edgePC endPC := rxRelease', 'endPC edgePC := rxRelease', 'installedImage'),
            ('Origins', 'Origins', 'WDMap firstCall otherCall edgePC',
             'WDMap firstCall firstCall edgePC', 'originMap'),
            ('Origins', 'Origins', 'WDFence firstCall otherCall edgePC',
             'WDFence firstCall otherCall otherCall', 'wardedImage'),
            ('Guarded', 'Guarded', 'SABefore endPC saFloor', 'SABefore endPC endPC', 'segmentBelow'),
            ('Guarded', 'Guarded', 'edgePC endPC := saRelease', 'endPC edgePC := saRelease', 'guardedImage'),
        ])
        # Both proof terms repeat their inputs. Change just the first
        # occurrence in the type, keeping the original proof intact.
        self.check_mutations([
            ('Sort0001', 'Sort0001', '(rxRow row1)', '(rxRow row2)', 'Sorted1'),
            ('Sequence', 'Sequence', '(rxCat (rxCat calls ', '(rxCat (rxCat rxNone ', 'Organized'),
        ], unique=False)

    def test_span_protection(self):
        self.check_mutations([
            ('SpanThread', 'SpanThread', 'go (inc p) k tail', 'go p k tail', 'saThread'),
            ('SpanBytes', 'SpanBytes', 'tr endPC p6 p7 h6', 'tr endPC p5 p7 h6', 'saBytes'),
            ('SpanDepth', 'SpanDepth', 'use resume38 frame30 ptr28', 'use resume38 ptr28 frame30', 'saDeeper'),
            ('SpanFixed', 'SpanFixed', 'saCap) b04 lWidth4', 'saCap) b02 lWidth2', 'saFixed'),
            ('SpanGate', 'SpanGate', 'field raLen6 b06 raCount6', 'field raLen2 b02 raCount2', 'saGate'),
            ('SpanBudget', 'SpanBudget', 'sbGrow1 (xMore xNone) (xMore xNone)', 'sbGrow1 (xMore xNone) xNone', 'sbGate'),
            ('SpanAccess', 'SpanAccess', 'step j (addr (xMore j))', 'step j (addr j)', 'saStride'),
            ('SpanClear', 'SpanClear', 'ih (inc p) (rxBefore W prior p)', 'ih (inc p) prior', 'saClear'),
        ])

    def test_program_headers(self):
        # Mutate the file-backed contents at all three non-code addresses,
        # not a proof witness or metadata hash. Also move the exclusive
        # BSS limit by one byte and disconnect the complete CPU consumer.
        script = self.staged_checker()
        quote, boundary, _ = script.read_text().partition('\nprove() {')
        self.assertTrue(boundary)
        script.write_text(quote + 'cp "$work"/{LoadRangePC,LoadIndex,Loaded,Positioned,Complete}.form "$src/"\n')
        subprocess.run(['bash', script, './form', 'kernel', KERNEL], check=True)
        cases = []
        for src, name, theorem in [
            ('LoadIndex', 'ldHeader', 'ldHeaderCopied'),
            ('LoadIndex', 'ldConstants', 'ldConstantsCopied'),
            ('LoadIndex', 'ldSeed', 'ldSeedCopied'),
            ('LoadRangePC', 'ldEnd', 'prepared'),
        ]:
            lines = (self.work / (src + '.form')).read_text().splitlines()
            line, = (s for s in lines if s.startswith(f'def {name} : XTape := '))
            end = line.index(' b') + 4
            changed = line[:end-2] + f'{int(line[end-2:end], 16) ^ 1:02x}'
            cases.append(('Loaded', src, line[:end], changed, theorem))
        cases.append(('Complete', 'Complete', 'edgePC endPC := ldRelease',
                      'endPC edgePC := ldRelease', 'installedFile'))
        self.check_mutations(cases)

    def test_all_loads(self):
        self.check_mutations([
            ('LoadGap', 'LoadGap', '=> lt x c -> LFalse', '=> lt x b -> LFalse', 'ldSeparate'),
            ('LoadNext', 'LoadNext', 'gap m n o ws wt', 'gap n n o ws wt', 'ldNext'),
            ('LoadInsert', 'LoadInsert', 'm o r (merge', 'm o o (merge', 'ldInsert'),
            ('LoadInsert', 'LoadInsert', 'df q (cd q (bc q qb))', 'df q (bc q qb)', 'ldInsert'),
            ('LoadPoint', 'LoadPoint', 'ih (inc p)', 'ih p', 'ldPoint'),
            ('LoadZeros', 'LoadZeros', '=> test q a XByte', '=> test q b XByte', 'ldZero'),
            ('LoadZeros', 'LoadZeros', 'test q b XByte b00 (m q))\n', 'test q b XByte b01 (m q))\n', 'ldZero'),
            ('LoadZeros', 'LoadZeros', '=> every q lo hi', '=> every a lo hi', 'ldExtent'),
        ])


    def test_read_only(self):
        self.check_mutations([
            ('LockGrow', 'LockGrow', 'u LFalse nb nh', 'u LFalse nb nb', 'roDecide'),
            ('LockBlock', 'LockBlock', 'height := xEnd W inc p t', 'height := p', 'roBlock'),
            ('LockUnion', 'LockUnion', 'h (ldMax W lt b) sb', 'h (ldMax W lt a) sb', 'roTaller'),
            ('LockWindow', 'LockWindow', 'rxSeries h hdr he', 'rxSeries h data he', 'roWindow'),
            ('LockCeiling', 'LockCeiling', 'dg q (cd q (bc q h))', 'dg q (bc q h)', 'roCeiling'),
            ('LockFind', 'LockFind', 'data fd (lit ro)', 'data fd (lit h)', 'roFind'),
            ('LockFix', 'LockFix', 'agree q covered P start', 'agree r covered P start', 'roFixed'),
            ('LockTrack', 'LockTrack', 'last t out live visible m', 'last out t live visible m', 'roTrack'),
            ('LoadStart', 'LoadStart', 'start locked grow lift', 'start win grow lift', 'ldStart'),
            ('LockProof', 'LockProof', 'send re ceiling', 'send stop ceiling', 'roProof'),
        ])

    def test_installed_console(self):
        self.check_mutations([
            ('LitRead', 'LitRead', '=> hit r hd', '=> hit r hc', 'lbConstants'),
            ('LitCode', 'LitCode', '(extend W base hold) code', '(extend W base hold) pre', 'lbCode'),
            ('LitTable', 'LitTable', 'hbShow xDrop xArg1', 'hbShow xDrop xDrop', 'lbRows'),
            ('LitPhrases', 'LitPhrases', 'hWarningOk)\n        (kLit W M e hpWarning)',
             'hWarningOk)\n        (kLit W M e hpWelcome)', 'lbStrings'),
            ('LitDynamic', 'LitDynamic', 'mode y ip (Q ip)', 'mode ip y (Q ip)', 'lbDynamic'),
            ('LitMode', 'LitMode', 'test zero one', 'test one one', 'lbFlag'),
            ('LitNumeric', 'LitNumeric', 'plus i j b16 bf0', 'plus i j b16 bf8', 'lbNumeric'),
            ('LitRestored', 'LitRestored', 'restore m p v', 'restore m v p', 'lbRestored'),
        ])

    def test_loaded_messages(self):
        # Reuse actual executable and load receipts, but corrupt one
        # quoted octet, post-instruction PC or file index at a time.
        script = self.staged_checker()
        quote, boundary, _ = script.read_text().partition('\nprove() {')
        self.assertTrue(boundary)
        script.write_text(quote + 'cp "$work"/{LoadRangePC,LoadIndex,Positioned,Label,Outcome,Landed,Brought,Powered}.form "$src/"\n')
        subprocess.run(['bash', script, './form', 'kernel', KERNEL], check=True)
        lines = (self.work / 'LoadIndex.form').read_text().splitlines()
        line, = (s for s in lines if s.startswith('def ldConstants : XTape := '))
        cases = []
        # Two messages, both terminating bytes and the very next byte
        # of the same constants tape. The expected suffix is not padding.
        for index in (0, 19, 20, 50, 51):
            prefix = ' b'.join(line.split(' b')[:index+1]) + ' b'
            byte = line[len(prefix):len(prefix)+2]
            cases.append(('Label', 'LoadIndex', prefix + byte,
                          prefix + f'{int(byte, 16) ^ 1:02x}', 'seenText'))
        cases.extend([
            ('Outcome', 'Outcome', 'LBAt elfBootTarget', 'LBAt elfBootReturn', 'atImage'),
            ('Landed', 'Landed', 'lbPlaced ldHead ldRO', 'lbPlaced ldHead ldRW', 'reachedImage'),
            ('Brought', 'Brought', 'pair step17 step18', 'pair step18 step17', 'wiredPorts'),
            ('Powered', 'Powered', 'odPlaced ldHead ldRO', 'odPlaced ldHead ldRW', 'poweredImage'),
        ])
        self.check_mutations(cases)

    def test_slot_separation(self):
        self.check_mutations([
            ('CellPoint', 'CellPoint', 'callerf8 basef0', 'basef0 callerf8', 'ctPoint'),
            ('CellPermit', 'CellPermit', 'permit p j room', 'permit p i room', 'ctPermit'),
            ('CellLast', 'CellLast', 'h5 h6 h7', 'h5 h6 h6', 'ctLast'),
            ('CellChain', 'CellChain', 'saBegin W M e i', 'saBegin W M e b00', 'ctIndex'),
            ('CellRank', 'CellRank', '=> g h', '=> f h', 'ctBackward'),
            ('CellBreak', 'CellBreak', 'ij q ri', 'ij q rj', 'ctBreak'),
            ('CellAdvance', 'CellAdvance', 'ctFirst W inc a', 'ctFirst W inc b', 'ctTrans'),
            ('CellProof', 'CellProof', 'ordered i j l r diff', 'ordered i i l l diff', 'ctBuild'),
        ])

    def test_native_console(self):
        self.check_mutations([
            ('OutletBoard', 'OutletBoard', 'row : dOutput m pc', 'row : dRegisters m pc', 'odRoots'),
            ('OutletStop', 'OutletStop', 'hit : P pckHalt', 'hit : P pcputByte', 'odHLeaf'),
            ('OutletPrint', 'OutletPrint', 'h : P pcputByte entryputByte', 'h : P pcputByte entrykHalt', 'odPrinted'),
            ('OutletPrint', 'OutletPrint', 'outputFramePutByteMask W M send)) => h',
             'outputFramePutByteMask W M wide)) => h', 'odPrinted'),
            ('OutletThere', 'OutletThere', 'grant W M inc e small big', 'grant W M inc e big small', 'odPermit'),
            ('OutletGrant', 'OutletGrant', 'takeRow a b xArg1', 'takeRow b a xArg1', 'odGrant'),
            ('OutletHardware', 'OutletHardware', '(quiet be9)', '(quiet bf4)', 'odTerminal'),
            ('OutletHardware', 'OutletHardware', '=> print m)', '=> halt m)', 'odTerminal'),
        ])

    def test_paid_stack(self):
        self.check_mutations([
            ('MeterEnter', 'MeterEnter', 'sub (zBaseAt u)', 'sub u', 'smEnter'),
            ('MeterPush', 'MeterPush', 'node child u r t', 'node child u r r', 'smCall'),
            ('MeterPush', 'MeterPush', 'out (kStore W M e m q n)', 'out (kStore W M e m q pc)', 'smCall'),
            ('MeterPop', 'MeterPop', 'let link := kUp W M e bp', 'let link := kUp W M e sp', 'smReturn'),
            ('MeterPop', 'MeterPop', 'up u P (up (xMore u)', 'up u P (up u', 'smReturn'),
            ('MeterFold', 'MeterFold', 'works s pc b n', 'works s pc b pc', 'smStep'),
            ('MeterSplit', 'MeterSplit', 'give v l s (xDone W) pc b n', 'give v l s (xDone W) pc b pc', 'smHere'),
            ('MeterSplit', 'MeterSplit', 'n prefix) q bytes', 'n (xVisit W pc b n prefix)) q bytes', 'smLater'),
        ])

    def test_boot_prices(self):
        # Quote the actual price cuts, including both native handoffs.
        # Do not assume a procedure number or a particular cut boundary.
        script = self.staged_checker()
        quote, boundary, _ = script.read_text().partition('\nprove() {')
        self.assertTrue(boundary)
        script.write_text(quote + 'cp "$work"/{LoadRangePC,Positioned,Powered,Paid,Mirrored,Charged,Rates,Proof*}.form "$src/"\n')
        subprocess.run(['bash', script, './form', 'kernel', KERNEL], check=True)
        terms = (self.work / 'Charged.form').read_text().split()
        root, main, push, nested = [x for x in terms if x.startswith('Weigh')]
        self.assertEqual(len({root, main, push, nested}), 4)
        self.check_mutations([
            ('Charged', 'Charged', f'{main} {push} {nested}', f'{nested} {push} {main}', 'chargedEntry'),
            ('Charged', 'Charged', 'fpBook elfBootSite', 'fpBook elfBootReturn', 'chargedEntry'),
            ('Charged', 'Charged', ') bb0 b00', ') ba8 b00', 'chargedEntry'),
            ('Paid', 'Paid', 'fpPlaced ldHead ldRO', 'fpPlaced ldHead ldRW', 'paidImage'),
            ('Mirrored', 'Mirrored', 'mrPlaced ldHead ldRO', 'mrPlaced ldHead ldRW', 'observedImage'),
        ])

    def test_initial_stack(self):
        self.check_mutations([
            ('FootRoot', 'FootRoot', 'enter e p xNone', 'enter e p (xMore xNone)', 'fpRoot'),
            ('FootCall', 'FootCall', 'pay e p q xNone zCredit zCredit', 'pay e p q xNone zCredit xNone', 'fpCall'),
            ('FootChild', 'FootChild', 'zExtend W M e p q xNone', 'zExtend W M e p q (xMore xNone)', 'fpChild'),
            ('FootChild', 'FootChild', 'zero child puts', 'zero child main', 'fpChild'),
            ('FootBegin', 'FootBegin', 'both top home', 'both top top', 'fpBegin'),
            ('FootSend', 'FootSend', '(hResume W M e) (addr hpPuts) arg', '(hMainSP W M e) (addr hpPuts) arg', 'fpSend'),
            ('FootSend', 'FootSend', '(addr hpPuts) arg', '(addr hpPuts) (addr xZero)', 'fpSend'),
            ('FootSplice', 'FootSplice', 'move a i x w end u (kAppend W xs extra)',
             'move a i x w end u (kAppend W extra xs)', 'fpAppend'),
        ])

    def test_physical_converse(self):
        self.check_mutations([
            ('MirrorStart', 'MirrorStart', 'kNext W M cpu read a c m', 'kNext W M cpu read a a m', 'mrBegin'),
            ('MirrorHeadStep', 'MirrorHeadStep', 'use s (xDone W)', 'use u (xDone W)', 'mrRoot'),
            ('MirrorCarry', 'MirrorCarry', 'accept m (xVisit W pc b n pre)', 'accept m pre', 'mrEarlier'),
            ('MirrorCarry', 'MirrorCarry', '=> P (xVisit W pc b n x)', '=> P x', 'mrEarlier'),
            ('MirrorCarry', 'MirrorCarry', 'n x) (xVisit W pc b n y)', 'n x) y', 'mrEarlier'),
            ('MirrorSplit', 'MirrorSplit', 'step j (xCount W v)', 'step (xCount W v) j', 'mrSplit'),
            ('MirrorReorder', 'MirrorReorder', 'prefix second first', 'prefix first second', 'mrSwap'),
            ('MirrorBeyond', 'MirrorBeyond', 'late pc b n rest gap path', 'early pc b n rest gap path', 'mrLate'),
        ])

    def test_instruction_steps(self):
        self.check_mutations([
            ('TickExit', 'TickExit', 'ix2 b74 d', 'ix2 b75 d', 'ixExit'),
            ('TickShift', 'TickShift', 'hp W M e n (q', 'hp W M e n (p', 'ixMove'),
            ('TickFall', 'TickFall', 'shift W M e n', 'shift W M e mid', 'ixPass'),
            ('TickFirst', 'TickFirst', 'xVisit W pc b (xEnd W inc pc b)', 'xVisit W pc b pc', 'ixFirst'),
            ('TickSplice', 'TickSplice', 'b c s u t h g', 'b c s s t h g', 'ixPair'),
            ('TickSplice', 'TickSplice', 'kAppend W h g', 'kAppend W g h', 'ixPair'),
            ('TickHardware', 'TickHardware', 'op rest g loc', 'op rest rest loc', 'ixDevice'),
            ('TickPrepend', 'TickPrepend', 'issue s u t m', 'issue s t t m', 'ixPush'),
        ])

    def test_instruction_cuts(self):
        # Keep the library, original row proofs and Delivered intact. A
        # missing scalar application must fail even for a one-fragment ELF.
        script = self.staged_checker()
        consumer = script.parent / 'GatherFiles.awk'
        text = consumer.read_text()
        old = '    stepping(result)'
        self.assertEqual(text.count(old), 1)
        consumer.write_text(text.replace(old, ''))
        self.check(LINUX, script=script, error='incomplete machine evidence: step totals')

        # Both terms still type-check, but the second now uses parts of
        # the first file, unlike the corresponding Delivered theorem.
        other = '    if (file==2) key[1]=1\n    stepping(tree(1,count))'
        consumer.write_text(text.replace(old, other))
        args = ['bash', script, './form', 'linux', LINUX, 'CloseProbe',
                LINUX.with_name('SessionProbe'), 'SessionProbe']
        bad = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertNotEqual(bad.returncode, 0)
        self.assertNotIn(COUNT, bad.stdout)
        self.assertIn('incomplete machine evidence: step parameters', bad.stdout)

    def test_live_origin(self):
        # Keep the actual store, bytes and guard. Change just the witness
        # for the address operand, without assuming a fixed row number.
        script = self.staged_checker()
        quote, boundary, _ = script.read_text().partition('\nprove() {')
        self.assertTrue(boundary)
        script.write_text(quote + 'cp "$work"/Proof*.form "$src/"\n')
        subprocess.run(['bash', script, './form', 'kernel', KERNEL], check=True)
        for part in sorted(self.work.glob('Proof*.form')):
            for line in part.read_text().splitlines():
                if line.startswith('theorem Bound') and '(lCell ' in line:
                    self.check_mutations([(part.stem, part.stem, '(lCell ', '(lImm ', line.split()[1])],
                                         unique=False)
                    return
        self.fail('no store with a stack address witness')

    def test_live_consumer(self):
        # A valid Stepped file alone still has a typed FRLink premise.
        script = self.staged_checker()
        text = script.read_text()
        done = '# Replay the original row subjects'
        self.assertEqual(text.count(done), 1)
        script.write_text(text.replace(done, ': >"$work/BindFreshFile.form.log"\n' + done))
        self.check(LINUX, script=script, error='incomplete machine evidence: segment unchecked boundFreshFile')

    def test_live_fetch(self):
        self.check_mutations([
            ('FreshMemory', 'FreshMemory', 'h bp sp w a cx', 'h bp sp w cx a', 'frMemStore'),
            ('FreshWrite', 'FreshWrite', 'XPairP h (ok w a)', 'XPairP h (ok w v)', 'frStores'),
            ('FreshDivide', 'FreshDivide', 'bits dx cx', 'bits ax cx', 'frDivide'),
            ('FreshMemory', 'FreshMemory', 'read base) w m a', 'read base) b08 m a', 'frMemLoad'),
            ('FreshMemory', 'FreshMemory', 'frMemLoad b08 xZero', 'frMemLoad b04 xZero', 'frMemory'),
            ('FreshFirst', 'FreshFirst', 'die mode b p m bp sp pc', 'die mode b p m bp sp ax', 'frFirst'),
            ('FreshCombine', 'FreshCombine', 's t h (fault r',
             's t (kAppend W h (xVisit W mid c mid (xDone W))) (fault r', 'frTrim'),
            ('FreshJoin', 'FreshJoin', 'trim W M byte inc e ok keep mode pc mid b c',
             'trim W M byte inc e ok keep mode pc mid b b', 'frJoin'),
        ])

    def test_stream_cut(self):
        # Keep both file-specific results. Drop just the bridge from
        # that stock to arbitrary mixed scalar and device paths.
        script = self.staged_checker()
        text = script.read_text()
        done = '# Replay the original row subjects'
        self.assertEqual(text.count(done), 1)
        script.write_text(text.replace(done, ': >"$work/BindStreamUse.form.log"\n' + done))
        self.check(LINUX, script=script, error='incomplete machine evidence: segment unchecked boundStreamUse')

    def test_mixed_refetch(self):
        self.check_mutations([
            ('StreamReturn', 'StreamReturn', 'signal m bp sp pc ax di si', 'signal m bp sp pc ax si di', 'stPort'),
            ('StreamEmit', 'StreamEmit', 'peripheral d q enabled decoded', 'peripheral d q decoded enabled', 'stPeripheral'),
            ('StreamFault', 'StreamFault', '=> k n d', '=> k n c', 'stFail'),
            ('StreamModes', 'StreamModes', '=> exit cut', '=> op cut', 'stResult'),
            ('StreamAppend', 'StreamAppend', 'kAppend W q v', 'kAppend W v q', 'stAppend'),
            ('StreamPacket', 'StreamPacket', 'use p ticks', 'use p (xDone W)', 'stPacket'),
            ('StreamProject', 'StreamProject', 'same (o W M XTest v k)', 'same k', 'stShare'),
            ('StreamErase', 'StreamErase', 'device d enabled decoded', 'plain decoded', 'stRead'),
        ])

    def test_native_bindings(self):
        # A valid service body cannot be reused at another entry or in
        # another slot. Keep the rest of the native bank unchanged.
        self.check_mutations([
            ('UprightPanic', 'UprightPanic', 'b05 b10 b00))) bp sp',
             'b06 b10 b00))) bp sp', 'urFatal'),
            ('UprightCpu', 'UprightCpu', 'xState W M (pack (ram m) (bx m) (dev m)) bp sp (addr b06',
             'xState W M (pack (ram m) (bx m) (dev m)) bp sp (addr b07', 'urFeature'),
            ('UprightBankStrings', 'UprightBankStrings', 'urMake W M pckCopy entrykCopy',
             'urMake W M pckFill entrykCopy', 'urInitStrings'),
            ('UprightBankRegisters', 'UprightBankRegisters', 'urMake W M pckRoot entrykRoot',
             'urMake W M pckSwitch entrykRoot', 'urInitRegisters'),
        ])

    def test_native_registers(self):
        self.check_mutations([
            ('UprightAllow', 'UprightAllow', 'action ok keep m bp sp pc', 'action ok keep m bp pc sp', 'urGranted'),
            ('UprightTuple', 'UprightTuple', 'whole m bp sp pc ax di si dx cx r8 r9',
             'whole m bp sp pc ax di si dx cx r9 r8', 'urFull'),
            ('UprightRestore', 'UprightRestore',
             'dState W M ram bp stack target ax di si dx cx r8 r9 (carry fg) xFalse;',
             'dState W M ram bp stack target ax di si dx cx r8 r9 xFalse (carry fg);', 'urRestoreLanding'),
            ('UprightDraw', 'UprightDraw', 'dState W M (pack (ram m) (bx m) t)',
             'dState W M (pack (ram m) (bx m) (dev m))', 'urTry'),
            ('UprightPort', 'UprightPort', 'portOut (dev m) b70 (lo8 (zx32 di))',
             'portOut (dev m) b70 (lo8 (zx32 si))', 'urWall'),
            ('UprightStore', 'UprightStore', 'a d si dx z r8 r9', 'a d si dx z r9 r8', 'urStoreLoop'),
            ('UprightTransfer', 'UprightTransfer', '(inc i) (inc j)', '(inc i) j', 'urCopy'),
            ('UprightWrite', 'UprightWrite', 'send be9 (low di) t2', 'send be9 (low si) t2', 'urPutByte'),
        ])

    def test_granted_execution(self):
        self.check_mutations([
            ('PatrolQuiet', 'PatrolQuiet', 'row l e key', 'row i e key', 'paClean'),
            ('PatrolPages', 'PatrolPages', 'rows (event m pc) slots', 'rows a slots', 'paNotice'),
            ('PatrolJoin', 'PatrolJoin', 'events W M a d e b i o p', 'events W M a d e b o i p', 'paBoth'),
            ('PatrolOffer', 'PatrolOffer', 'base W M m bp sp q ax di si', 'base W M m bp sp q ax si di', 'paChoice'),
            ('PatrolOffer', 'PatrolOffer', 'kPlain W M e n x', 'kPlain W M e q x', 'paChoice'),
            ('PatrolMove', 'PatrolMove', 'kAppend W h g', 'kAppend W g h', 'paMove'),
            ('PatrolMove', 'PatrolMove', 'stable m pc loc', 'stable image pc loc', 'paMove'),
            ('PatrolPick', 'PatrolPick', 'accepted l s pc b n', 'accepted l s n b pc', 'paPick'),
        ])

    def test_static_origins(self):
        self.check_mutations([
            ('WardQueue', 'WardQueue', 'first mx', 'first my', 'wdTrack'),
            ('WardQueue', 'WardQueue', 'second my', 'second mx', 'wdTrack'),
            ('WardFence', 'WardFence', 'table W addr (addr a)', 'table W addr (addr b)', 'wdResolve'),
            ('WardConnect', 'WardConnect', 'hl hm)', 'hl hn)', 'wdJoin'),
            ('WardConnect', 'WardConnect', 'hu hn)', 'hu hm)', 'wdJoin'),
            ('WardMember', 'WardMember', 'never q (same (lt q) later)', 'never q later', 'wdPlace'),
            ('WardLength', 'WardLength', 'saAdvance a t z slice', 'saAdvance a t a slice', 'wdCut'),
            ('WardExclude', 'WardExclude', 'eq : DEq W (addr a) q', 'eq : DEq W (addr b) q', 'wdTable'),
        ])

    def test_physical_launch(self):
        self.check_mutations([
            ('VoyageInitial', 'VoyageInitial', 'xHolds after', 'xHolds before', 'voFixed'),
            ('VoyageBegin', 'VoyageBegin', 'path mid xVisibleId', 'path t xVisibleId', 'voBegin'),
            ('VoyageCommon', 'VoyageCommon', 'fetch s mid out first h', 'fetch s mid out first ticks', 'voJoin'),
            ('VoyageContinue', 'VoyageContinue', 'history more final tail walk', 'history more final more walk', 'voExtend'),
            ('VoyageAnswer', 'VoyageAnswer', 'ahead w end u extra path', 'ahead w end u h path', 'voAnswer'),
            ('VoyageAhead', 'VoyageAhead', 'next out vis live', 'next t vis live', 'voProceed'),
            ('VoyageRoute', 'VoyageRoute', 'setup go path out ticks here', 'setup go path mid ticks here', 'voCreate'),
            ('VoyageInventory', 'VoyageInventory', '=> ready', '=> pass', 'voSelect'),
        ])

    def test_joint_installation(self):
        self.check_mutations([
            ('JointStrings', 'JointStrings', 'urInitStrings W M times more', 'urInitStrings W M more times', 'jvInitStrings'),
            ('JointMode', 'JointMode', 'nInitMode W M get put narrow alu sys cr lo hi', 'nInitMode W M get put narrow alu sys cr hi lo', 'jvInitMode'),
            ('JointOutput', 'JointOutput', 'above send wide rep sleep reply)\n      (urInitOutput', 'above wide send rep sleep reply)\n      (urInitOutput', 'jvInitOutput'),
            ('JointAssemble', 'JointAssemble', 'dRegisters dRandom dEvents;', 'dRegisters dRandom dRandom;', 'jvBoard'),
            ('JointIssue', 'JointIssue', 'mount photo W M event', 'mount photo W M (fun (m : M) => event image)', 'jvStart'),
            ('JointIssue', 'JointIssue', 'mount photo W M event deck', 'mount photo W M (fun (m : M) (at : W) => event m pc) deck', 'jvStart'),
            ('JointExtract', 'JointExtract', 'nContrast sites (gPrint batch)', 'nContrast sites prefix', 'jvImage'),
            ('JointExtract', 'JointExtract', 'pin W M addr byte inc win', 'pin W M addr byte inc base', 'jvImage'),
        ])

    def test_hardware_application_mutations(self):
        self.check_mutations([
            ('HarborFile', 'HarborFile', 'advance hdr data seed text sites batch fixed before after shelf hear bridge run', 'advance data hdr seed text sites batch fixed before after shelf hear bridge run', 'hbPlaced'),
            ('HarborUpgrade', 'HarborUpgrade', 'route rows stock pin a b prefix eq', 'route rows stock pin b a prefix eq', 'hbUpgrade'),
            ('HarborLift', 'HarborLift', 'test ord stored reg io image ip order', 'test ord stored reg io image (inc ip) order', 'hbLift'),
            ('HarborTapes', 'HarborTapes', 'edge stop raw body calls rxNone paid plain prefix part', 'edge stop body raw calls rxNone paid plain prefix part', 'hbTapes'),
            ('HarborChart', 'HarborChart', 'let text := xJoin raw body;', 'let text := xJoin body raw;', 'hbChart'),
            ('HarborLock', 'HarborLock', 'mwWin W (roView W inc lit h hdr ro data text)', 'mwWin W (roView W inc lit h hdr ro text data)', 'hbWindow'),
            ('HarborLoad', 'HarborLoad', 'report (MWLoaded W M (bmRam W)', 'report (MWLoaded W M (bmIO W)', 'hbMemory'),
            ('HarborReady', 'HarborReady', 'lit byte inc image pc', 'lit byte inc image (inc pc)', 'hbReady'),
            ('HarborCall', 'HarborCall', 'mwAtSetup a b', 'mwAtSetup b a', 'hbFinite'),
            ('HarborReady', 'HarborReady', 'roAdd W window view', 'roAdd W window window', 'hbReady'),
            ('HarborPair', 'HarborPair', 'stop stored reg io image event', 'stop io reg stored image event', 'hbPass'),
            ('HarborFeed', 'HarborFeed', 'voServe base rows hardware', 'voServe base (fun (a b : XTape) => rows b a) hardware', 'hbFeed'),
            ('HarborSail', 'HarborSail', 'file cost watch arg start s run', 'file cost watch arg (event image ip) s run', 'hbSail'),
        ])

    def test_generated_inventory(self):
        self.check_mutations([
            ('GatherForward', 'GatherForward', 'right r hy a b i o p g', 'right r hy b a i o p g', 'gForward'),
            ('GatherBackward', 'GatherBackward', '=> right m', '=> left m', 'gBackward'),
            ('GatherJoin', 'GatherJoin', 'join s t l r', 'join s t r l', 'gJoin'),
            ('GatherComplete', 'GatherComplete', 'join l r hl hr', 'join l l hl hl', 'gComplete'),
            ('GatherRow', 'GatherRow', 'pair lft rgt', 'pair lft lft', 'gChecked'),
            ('GatherEight', 'GatherEight', 'gJoin g h hg hh', 'gJoin h g hh hg', 'gOctet'),
            ('GatherPrint', 'GatherPrint', 'nExpose a b i o', 'nExpose a b o i', 'gPhoto'),
            ('GatherTape', 'GatherTape', 'ih (inc p)', 'ih p', 'gReadTape'),
            ('GatherSites', 'GatherSites', '=> h r u', '=> h r l', 'gReadScript'),
            ('GatherAgree', 'GatherAgree', 'load p b r', 'load p a l', 'gConsistent'),
        ])

    def test_entry_cuts(self):
        # Keep all six-field row proofs. Omitting a projection, changing its
        # full tuple, or omitting its file consumer must each fail closed.
        script = self.staged_checker()
        builder = script.parent / 'Gather.awk'
        saved = builder.read_text()
        old = 'if (kernel && (b[1] in watch))'
        self.assertEqual(saved.count(old), 1)
        builder.write_text(saved.replace(old, 'if (kernel && (b[1] in watch) && watch[b[1]]!=8)'))
        self.check(KERNEL, kernel=True, script=script, error='machine input: gather omitted entry row')

        old = 'label=id==8 ? "(ig8 elfBootTarget)"'
        self.assertEqual(saved.count(old), 1)
        builder.write_text(saved.replace(old, 'label=id==8 ? "(ig8 hpPuts)"'))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration Focus8 failed type checking', log)
        builder.write_text(saved)

        consumer = script.parent / 'GatherFiles.awk'
        text = consumer.read_text()
        old = 'if (kernel) opening(result)'
        self.assertEqual(text.count(old), 1)
        consumer.write_text(text.replace(old, ''))
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: Delivered.entryOpened')

    def test_generated_cuts(self):
        # Genuine linked bytes and all row/Bound judgments survive. Remove
        # only a leaf of the search tree, then reuse a sibling's proof.
        script = self.staged_checker()
        builder = script.parent / 'Gather.awk'
        saved = builder.read_text()
        self.assertEqual(saved.count('if (row) {'), 1)
        builder.write_text(saved.replace('if (row) {', 'if (row && NR!=1) {'))
        self.check(LINUX, script=script, error='incomplete machine evidence: bundle index')
        old = 'v=v " " checked[i]'
        self.assertEqual(saved.count(old), 1)
        builder.write_text(saved.replace(old, 'v=v " " checked[i==2 ? 1 : i]'))
        log = self.check(LINUX, script=script, error=PROOF)
        self.assertIn('declaration joined1 failed type checking', log)
        builder.write_text(saved)

        # A well-typed table library with no applied file theorem must fail.
        consumer = script.parent / 'GatherFiles.awk'
        text = consumer.read_text()
        end = 'END { if (failed) exit 1; release() }'
        self.assertEqual(text.count(end), 1)
        consumer.write_text(text.replace(end, ''))
        self.check(LINUX, script=script, error='incomplete machine evidence: totals')

    def test_disjoint_images(self):
        # A pair of independently valid files share one checker invocation.
        # Rebinding the second receipt to the first still type-checks in
        # isolation, but must not pass reconciliation with the quote.
        script = self.staged_checker()
        args = ['bash', script, './form', 'linux', LINUX, 'CloseProbe',
                LINUX.with_name('SessionProbe'), 'SessionProbe']
        ok = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(ok.returncode, 0, ok.stdout)
        self.assertIn('fragments of 2 image', ok.stdout)
        consumer = script.parent / 'GatherFiles.awk'
        text = consumer.read_text()
        self.assertEqual(text.count('key[++count]=$2'), 1)
        consumer.write_text(text.replace('key[++count]=$2', 'key[++count]=1'))
        bad = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertNotEqual(bad.returncode, 0)
        self.assertNotIn(COUNT, bad.stdout)
        self.assertIn('incomplete machine evidence: file input', bad.stdout)

    def test_hardware_application(self):
        self.missing_receipt('QuoteNative.awk', 'Mounted', 'installedHardware')

    def test_native_inventory(self):
        self.check_mutations([
            ('NativeCount', 'NativeCount', 'dfNo xArg2 knC dfCX', 'dfNo xArg2 knC dfSI', 'dfCount'),
            ('NativeAccumulator', 'NativeAccumulator', 'dfNo xArg4 knCA dfAX', 'dfNo xArg4 knCA dfCX', 'dfAccumulator'),
            ('NativePanel', 'NativePanel', 'nCell W M a b i o d p g) :=', 'nCell W M a a i o d p g) :=', 'nMake'),
            ('NativeVectors', 'NativeVectors', 'dState W M (kStore W M e m a', 'dState W M (kStore W M e m sp', 'nVectorsOne'),
            ('NativeSave', 'NativeSave', 'let m0 := kStore W M e m (SaveFrameSpill W M e) sp', 'let m0 := kStore W M e m (SaveFrameSpill W M e) bp', 'nSys'),
            ('NativeRestore', 'NativeRestore', 'finish (sys m0f (read b20))', 'finish (sys m0f (read b60))', 'nPop'),
            ('NativeSleep', 'NativeSleep', 'reply (byte b00) m', 'reply (byte b01) m', 'nStop'),
            ('NativeStore', 'NativeStore', 'ih (xWr W M XTest e w m d a)', 'ih (xWr W M XTest e w m a d)', 'nStoreLoop'),
            ('NativeDraw', 'NativeDraw', 'zero (dec cx) (next', 'zero (inc cx) (next', 'nTry'),
            ('NativePrefix', 'NativePrefix', 'scan di si (zf XTest) (nBit zf prior)', 'scan si di (zf XTest) (nBit zf prior)', 'nPrefix'),
        ])

    def test_native_receipts(self):
        # Turn the success branch after RDRAND into its opposite.
        # No source, address, extent, or register annotation has changed.
        off, _ = locate(KERNEL, 'entropyTry')
        data = bytearray(KERNEL.read_bytes())
        self.assertEqual(data[off:off + 6], bytes.fromhex('48 0f c7 f0 72 05'))
        data[off + 4] = 0x73
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        log = self.check(candidate, kernel=True, error=PROOF)
        self.assertIn('declaration seenRandom failed type checking', log)

        # Now keep the pristine ELF and all its finite tape proofs. Only
        # the quoted outgoing projection loses the newly drawn AX.
        script = self.staged_checker()
        quote = script.parent / 'QuoteNative.awk'
        text = quote.read_text()
        old = 'nativeSite("entropyTry","entropyTry","knC knCA")'
        self.assertEqual(text.count(old), 1)
        quote.write_text(text.replace(old, old.replace('knCA', 'knC')))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration seenRandom failed type checking', log)

    def test_native_omission(self):
        # A valid manifest and all per-site obligations are insufficient
        # without their application to the installed traversal.
        self.missing_receipt('QuoteNative.awk', 'Mounted', 'installedBoard', 'installedHardware')

    def test_native_dispatch(self):
        self.check_mutations([
            ('DriveCarry', 'DriveCarry', 'dfCarryNo xArg2 dfHit', 'dfYes xId kCF (xFeedsId kCF)', 'dfCarry'),
            ('AutoKeys', 'AutoKeys', 'eq : DEq W a pc', 'eq : DEq W pc pc', 'nMatch'),
            ('AutoSearch', 'AutoSearch', 'equal (addr a) pc Z', 'equal (addr b) pc Z', 'nSearch'),
            ('AutoNo', 'AutoNo', 'miss : NHit W M addr port inc env deck m pc l', 'miss : NHit W M addr port inc env deck m sp l', 'nNo'),
            ('AutoNext', 'AutoNext', 'pair vo (act', 'pair vi (act', 'nNextProof'),
            ('AutoLocate', 'AutoLocate', 'use a b i o d p g row', 'use a a i o d p g row', 'nLocate'),
            ('AutoIndex', 'AutoIndex', 'let out := KReady W M (d e) e b', 'let out := KReady W M (d e) e a', 'nValid'),
            ('AutoBus', 'AutoBus', '=> use l m bp sp ax', '=> use l m bp bp ax', 'nRequest'),
            ('AutoYes', 'AutoYes', 'hit : NHit W M addr port inc env deck m pc l', 'hit : NHit W M addr port inc env deck m ax l', 'nYes'),
        ])

    def test_round_execution(self):
        self.check_mutations([
            ('RoundProject', 'RoundArguments', 'tShort bba b00)) raw ->', 'tShort bbb b00)) raw ->', 'wArguments'),
            ('RoundLegal', 'RoundChecks', 'ax raw -> WLow W M e bor shr ip sp ->', 'ax raw -> WLow W M e bor shr ip ip ->', 'wLegal'),
            ('RoundPin', 'RoundData', 'JFull W inc win q -> HEq', 'JFull W inc win (inc q) -> HEq', 'wReadAny'),
            ('RoundInputs', 'RoundData', 'tid m -> TKernelData W M e frame task tid n', 'tid m -> TKernelData W M e frame task task n', 'wCarry'),
            ('RoundKept', 'RoundKept', 'ip n tid raw) :=', 'ip n ax raw) :=', 'wAfter'),
            ('RoundSanitize', 'RoundSanitize', 'ip n ax (ySanitize W M e band bor raw)) :=', 'ip n ax raw) :=', 'wSanitized'),
            ('RoundRegisters', 'RoundRegisters', 'bp sp ip ax di si dx r8 r9 saved :=', 'bp sp ip ax di si dx r8 r8 saved :=', 'wRegisters'),
            ('RoundAt', 'RoundAt', 'dx ip r8 r9 saved) :=', 'dx sp r8 r9 saved) :=', 'wAt'),
            ('RoundJoin', 'RoundJoin', 'raw ip start task tid :=', 'raw ip start task task :=', 'wJoin'),
            ('RoundDoor', 'RoundDoor', 'QCertified code tpTrap', 'QCertified code tpVec', 'wDoor'),
            ('RoundConnect', 'RoundResult', 'ip := kSlot W M e pc b02;', 'ip := kSlot W M e pc b01;', 'wConnect'),
        ])

    def test_round_receipts(self):
        # All individual trap spans and the handler remain valid; the
        # measured last CALL still has to be joined to the actual entry.
        self.missing_receipt('QuoteVisit.awk', 'Visited', 'installedCall')

    def test_tid_execution(self):
        self.check_mutations([
            ('TidUpdate', 'TidPrimitive', 'W (tLoc W M e n d) n) next', 'W n (tLoc W M e n d)) next', 'tBranch'),
            ('TidUpdate', 'TidPrimitive', '(kSub W M e x y)) v', '(kSub W M e y x)) v', 'tSat'),
            ('TidNested', 'TidPrimitive', 'bp slot landing di si)', 'bp slot landing si di)', 'tCall2'),
            ('TidChanged', 'TidRam', '(tSet W r d x)', '(tSet W r d (r d))', 'tWriteLive'),
            ('TidUnwind', 'TidStack', '(kUp W M e (kDown W M e slot))) link', '(kUp W M e slot)) link', 'tLinkRead'),
            ('TidAct', 'TidSection', 'go (a m) (b (put m))', 'go (a m) (b m)', 'tAct'),
            ('TidDecode', 'TidTable', 'tgSelect)) b32 ->', 'tgSelect)) b31 ->', 'tSelector'),
            ('TidReport', 'TidResult', 'TReply W M go I e frame task tid bp', 'TReply W M go I e frame task task bp', 'tReport'),
            ('TidSubtract', 'TidOffset', '(xS8 b30))) (kLit W M e (xS8 b02))', '(xS8 b30))) (kLit W M e (xS8 b01))', 'tASCII'),
            ('TidRespect', 'TidProtect', '(place d) q) -> P xFalse', '(place d) q) -> P xTrue', 'tConserve'),
        ])

    def test_tid_receipts(self):
        # Alter only the read-only dispatch byte. No opcode, relocation,
        # instruction length, table length or ELF address has changed.
        data = bytearray(KERNEL.read_bytes())
        table, _ = locate(KERNEL, 'Gate_Table')
        self.assertEqual(data[table + 186], ord('2'))
        data[table + 186] = ord('3')
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        self.check(candidate, kernel=True, error='string mismatch: Gate_Table')

        # Make source and ELF agree on a changed dispatch (39 <-> 186).
        # Source equality alone is no longer enough for acceptance.
        script = self.staged_checker()
        routes = self.work / 'Routes.form'
        text = routes.read_text()
        marker = 'pid : 39;\n  tid : 186;'
        self.assertEqual(text.count(marker), 1)
        routes.write_text(text.replace(marker, 'pid : 186;\n  tid : 39;'))
        self.assertEqual(data[table + 39], ord('1'))
        data[table + 39], data[table + 186] = ord('2'), ord('1')
        candidate.write_bytes(data)
        log = self.check(candidate, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration symbolsRead failed type checking', log)

    def test_tid_omission(self):
        self.missing_receipt('QuoteTid.awk', 'Routed', 'installedTid')

    def test_tid_rows(self):
        # Replace one required row by its real, independently proved
        # predecessor. Both bundles are valid individually, not here.
        script = self.staged_checker()
        quote = script.parent / 'QuoteTid.awk'
        text = quote.read_text()
        marker = 'tidSlice("kernelTrap",20,1,10)'
        self.assertEqual(text.count(marker), 1)
        quote.write_text(text.replace(marker, 'tidSlice("kernelTrap",19,1,10)'))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration selectedLookup failed type checking', log)

    def test_return_execution(self):
        self.check_mutations([
            ('ReturnEnter', 'ReturnEnter', 'go (hInput W M e m bp sp', 'go (hInput W M e m bp bp', 'yEnter'),
            ('ReturnResume', 'ReturnResume', 'go (yAtResume W M e m bp sp ax)', 'go (yAtResume W M e m bp sp sp)', 'yResume'),
            ('ReturnCons', 'ReturnTruth', '(zf f) prog (no f)', '(zf f) (no f) prog', 'yCons'),
            ('ReturnSameRead', 'ReturnMemory', 'HEq W (f d) (yRead W M e m sp d)', 'HEq W (f d) (yRead W M e m sp b98)', 'ySameRead'),
            ('ReturnFields', 'ReturnMemory', 'HEq W (f b90) (yUserCS', 'HEq W (f ba8) (yUserCS', 'yFields'),
            ('ReturnSafe', 'ReturnMemory', 'keep (yPatched W M e put band bor m sp tag)', 'keep (yPatched W M e put band bor m tag sp)', 'ySafe'),
            ('ReturnFast', 'ReturnPop', 'b7b b05) xTrue', 'b7b b05) xFalse', 'yFast'),
            ('ReturnSlow', 'ReturnPop', 'field m sp xFalse)', 'field m sp xTrue)', 'ySlow'),
            ('ReturnPanic', 'ReturnDead', 'go (hHere W M e m bp sp', 'go (hHere W M e m bp bp', 'yPanic'),
        ])

    def test_trap_execution(self):
        self.check_mutations([
            ('VisitEvents', 'VisitTrigger', 'R (x2 b0f b05) (keSysHW W M e put flags install) ->', 'R (x2 b0f b06) (keSysHW W M e put flags install) ->', 'qSysReady'),
            ('VisitOriginalMask', 'VisitOriginalMask', 'let a := put b0b m raw', 'let a := put b0b m z', 'qMaskedOrigin'),
            ('VisitDelivery', 'VisitDelivery', 'pc) code (qUser', 'pc) pc (qUser', 'qRaiseOne'),
            ('VisitTimer', 'VisitTimer', 'timer : QBit (qTest W M e m sp b78 b20)', 'timer : QBit (qTest W M e m sp b78 b21)', 'qTimer'),
            ('VisitLabel', 'VisitLabel', 'qFrameRead W M e m b78', 'qFrameRead W M e m b70', 'qLabelProof'),
            ('VisitChoice', 'VisitChoice', 'sp b70 b0f) xTrue', 'sp b70 b0f) xFalse', 'qSignal'),
            ('VisitSnapshot', 'VisitSnapshot', 'qSnap W M e put m sp', 'qSnap W M e put m bp', 'qSnapshot'),
            ('VisitStride', 'VisitStride', 'qSlotAddress hi lo', 'qSlotAddress lo hi', 'qIndex'),
            ('VisitInvoke', 'VisitInvoke', 'hPush W M e m sp (lit qResume)', 'hPush W M e m sp (lit qGate)', 'qDirect'),
        ])

    def test_trap_receipts(self):
        # Find the unique direct CALL between bootSnapshot and bootValidate
        # that lands on kernelTrap. Both addresses are in the same text LOAD.
        data = KERNEL.read_bytes()
        start, _ = locate(KERNEL, 'bootSnapshot')
        stop, _ = locate(KERNEL, 'bootValidate')
        target, _ = locate(KERNEL, 'kernelTrap')
        sites = [p for p in range(start, stop - 4) if data[p] == 0xe8
                 and p + 5 + struct.unpack_from('<i', data, p + 1)[0] == target]
        self.assertEqual(len(sites), 1)
        end, _ = locate(KERNEL, 'bootSys')
        for offset, name in [(sites[0] + 1, 'trapTarget'), (end - 1, 'trapVectors')]:
            with self.subTest(name=name):
                # Change only the displacement or the last slot's padding.
                broken = bytearray(data)
                broken[offset] ^= 1
                candidate = self.work / KERNEL.name
                candidate.write_bytes(broken)
                log = self.check(candidate, kernel=True, error=PROOF)
                self.assertIn(f'declaration {name} failed type checking', log)

        # Even when every individual vector, span and target is proved,
        # omitting the application to the actual code must fail closed.
        self.missing_receipt('QuoteVisit.awk', 'Visited', 'installedTraps', 'installedCall')

    def staged_checker(self):
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        for src in CHECK.parent.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)
        return script

    def missing_receipt(self, adapter, module, theorem, *dependents):
        script = self.staged_checker()
        quote = script.parent / adapter
        text = quote.read_text()
        # Omit consumers as well so the remaining module is well typed.
        # The publisher itself must detect the absent checked receipt.
        for name in (theorem, *dependents):
            marker = f'print "theorem {name} :'
            self.assertEqual(text.count(marker), 1)
            text = text.replace(marker, f'print "# omitted {name} :')
        quote.write_text(text)
        self.check(KERNEL, kernel=True, script=script,
                   error=f'incomplete machine evidence: {module}.{theorem}')

    def test_return_receipts(self):
        # Preserve all distances and all generated code. Change just
        # STC to CLC in the guard cascade, then CLC to STC on fallback.
        data = KERNEL.read_bytes()
        slow, _ = locate(KERNEL, 'bootIret')
        self.assertEqual(data[slow-3:slow+1], bytes.fromhex('f9 eb 01 f8'))
        for offset in (slow - 3, slow):
            with self.subTest(offset=offset):
                broken = bytearray(data)
                broken[offset] ^= 1
                candidate = self.work / KERNEL.name
                candidate.write_bytes(broken)
                log = self.check(candidate, kernel=True, error=PROOF)
                self.assertIn('declaration returnBytes failed type checking', log)

        self.missing_receipt('QuoteReturn.awk', 'Returned', 'installedReturns')

    def test_user_access(self):
        self.check_mutations([
            ('UserExpose', 'UserExpose', 'check z -> USame W (rd z b0c)', 'check z -> USame W (rd z b15)', 'uExpose'),
            ('UserConvey', 'UserConvey', ': UGrant W M e n cr v a :=', ': UGrant W M e n cr v v :=', 'uRelay'),
            ('UserAway', 'UserAway', 'uStore W M e n a x) :=', 'uStore W M e n v x) :=', 'uUnchanged'),
            ('UserEpoch', 'UserEpoch', 'UResume W M n ip r t', 'UResume W M m ip r t', 'uEpoch'),
            ('UserFaultState', 'UserFaultState', 'let cr2 := uRegister W M lit ctrl b02', 'let cr2 := uRegister W M lit ctrl b03', 'uPageFault'),
            ('UserAdmit', 'UserAdmit', '=> f v x l))', '=> g v x l))', 'uAdmit'),
            ('UserReadCR', 'UserReadCR', 'b02 pcreadFault entryreadFault :=', 'b03 pcreadFault entryreadFault :=', 'uCR2'),
            ('UserCommit', 'UserCommit', 'uUpdate W M e h m) n :=', 'uUpdate W M e l m) n :=', 'uCommitted'),
            ('UserDecline', 'UserDecline', 'uFailed W v x l uOutside', 'uFailed W v x l b06', 'uNoDoor'),
        ])

    def test_page_execution(self):
        self.check_mutations([
            ('PageArithmetic', 'PageArithmetic', 'jEndSum W M e v c;', 'jEndSum W M e v v;', 'jCalculate'),
            ('PageResolve', 'PageResolve', 't W zero res', 't W res zero', 'jResolve'),
            ('PageShortLeave', 'PageShortLeave', '(kUp W M e sp) ret out;', '(kUp W M e sp) ret bp;', 'jLimitEnd'),
            ('PageEnter', 'PageEnter', 'xZero) v how ok', 'xZero) how v ok', 'jEnter'),
            ('PageTurn', 'PageTurn', 'jSat W M e x y);', 'jSat W M e y x);', 'jTurn'),
            ('PageMasked', 'PageMasked', 'let ps := lit (uByte b80);', 'let ps := lit (uByte b01);', 'jMasked'),
            ('PageBegin', 'PageBegin', 'jWrite W M e p a jkVA v;', 'jWrite W M e p a jkVA how;', 'jHomes'),
            ('PagePin', 'PagePin', 'JPin W M e mem inc win m I q b :=', 'JPin W M e mem inc win m I b b :=', 'jPin'),
            ('PageFuture', 'PageFuture', 'JFuture W M e I cr v a (uSlot W M e v z b0c)', 'JFuture W M e I cr v a (uSlot W M e v y b0c)', 'jFuture'),
            ('PageService', 'PageService', 'once m bp sp pc live', 'once m sp bp pc live', 'jService'),
        ])

    def test_page_receipts(self):
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        for src in CHECK.parent.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)

        # The source and the ELF still agree. Starting the real walk at
        # bit 38 instead of 39 must conflict with the four-level profile.
        src = self.work / 'Pages.form'
        original = src.read_text()
        proc = original.index('proc pgWalk va create\n')
        stmt = original.index('shift = 39\n', proc, original.index('\nend\n', proc))
        src.write_text(original[:stmt] + original[stmt:].replace('shift = 39', 'shift = 38', 1))
        data = bytearray(KERNEL.read_bytes())
        start, _ = locate(KERNEL, 'fk_2_pgWalk')
        end, _ = locate(KERNEL, 'fk_2_pgPermitted')
        ins = bytes.fromhex('48 c7 c0 27 00 00 00 48 89 45 e0')
        self.assertEqual(data.count(ins, start, end), 1)
        data[data.index(ins, start, end) + 3] = 38
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        log = self.check(candidate, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration issuedInit failed', log)
        src.write_text(original)

        # RET does not *execute* its sequential successor. The measured
        # extent of its instruction bytes must still end at exactly that PC.
        profile = script.parent / 'PageActions.form'
        profile_text = profile.read_text()
        key = 'jpValid jbValid jpInvalid'
        self.assertEqual(profile_text.count(key), 1)
        profile.write_text(profile_text.replace(key, 'jpValid jbValid jpAfterLimit'))
        log = self.check(KERNEL, kernel=True, script=script, error=PROOF)
        self.assertIn('declaration measuredLimit failed', log)
        profile.write_text(profile_text)

        # The two profiles are no longer independent of execution. Keep
        # the leaf proofs intact, then omit each final application in turn.
        quote = script.parent / 'QuotePages.awk'
        text = quote.read_text()
        marker = 'print "theorem installedPages :'
        self.assertEqual(text.count(marker), 1)
        # Preserve the output stream so that close() itself is not the
        # reason for rejection. Only the theorem must disappear.
        partial = text.replace(marker, 'print "# omitted installedPages :')
        quote.write_text(partial)
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: Measured.installedPages')
        key = 'print "theorem " name " : JProfile '
        self.assertEqual(partial.count(key), 1)
        quote.write_text(partial.replace(key, 'if (name!="measured") ' + key))
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: Measured.measured')

    def test_stack_laws(self):
        self.check_mutations([
            ('StackCost', 'StackCost', 'pack fu ft fq', 'pack fu fr fq', 'zPay'),
            ('StackSpend', 'StackSpend', 'zSpentExact zThrice zNThrice', 'zSpentExact zTwice zNTwice', 'zWalkPays'),
            ('StackEntry', 'StackEntry', 'zOpen u r', 'zOpen r u', 'zEntryOpen'),
            ('StackSafety', 'StackSafety', 'zWithin (zBottom p u)', 'zWithin (zBaseAt u)', 'zRegion'),
            ('StackSend', 'StackSend', 'm sp n) bp sp', 'm sp pc) bp sp', 'zSend'),
            ('StackRestore', 'StackRestore', 'let q := loc (zBaseAt u)', 'let q := loc (xMore u)', 'zRestore'),
            ('StackHomes', 'StackHomes', 'zSHBare zSH0 zSH1', 'zSHBare zSH1 zSH0', 'zEnters'),
            ('StackFetch', 'StackFetch', 'mem fp st target head', 'mem st fp target head', 'zFetch'),
        ])

    def test_output_prefix(self):
        self.check_mutations([
            ('HeadTurn', 'HeadTurn', 'linePut saved bp sp v', 'linePut saved bp sp q', 'hRunTurn'),
            ('HeadReturn', 'HeadReturn', 'linePuts m bp sp q ok', 'linePuts m bp sp ret ok', 'hRunPuts'),
            ('HeadSlots', 'HeadSlots', 'pc (result caller)', 'pc (result ret)', 'hRuleLeave'),
            ('HeadData', 'HeadData', 'cons p v s (hsdPresent', 'cons (inc p) v s (hsdPresent', 'hToString'),
            ('HeadPacket', 'HeadPacket', 'act m bp sp di ok', 'act m bp sp bp ok', 'hRuleHalt'),
            ('HeadPoints', 'HeadPoints', 'resume frame ptr data link', 'resume frame data ptr link', 'hPoint'),
            ('HeadState', 'HeadState', 'nz (lit hpRefuse) (lit hpCheck)', 'nz (lit hpCheck) (lit hpRefuse)', 'hProgress'),
            ('HeadLoopObs', 'HeadLoopObs', 'logged pushed v goal', 'logged pushed q goal', 'hLogLoop'),
        ])

    def test_generated_dispatch(self):
        self.check_mutations([
            ('DriveFeeds', 'DriveFeeds', '(dfArg5 l live)', '(dfArg6 l live)', 'dFeeds'),
            ('DriveSearch', 'DriveSearch', 'eq (addr a) pc P', 'eq (addr b) pc P', 'dSearch'),
            ('DriveShape', 'DriveShape', 'pair vo (plan', 'pair vi (plan', 'dStep'),
            ('DriveNext', 'DriveNext', 'table l live pc (pick', 'table l live sp (pick', 'dResolve'),
            ('DriveBlocks', 'DriveBlocks', 'dFiniteJoin l r (dFiniteBody', 'dFiniteJoin r l (dFiniteBody', 'dFiniteBlock'),
            ('AskSweep', 'AskSweep', 'step pc b n h j', 'step n b pc h j', 'aScan'),
            ('DriveTogether', 'DriveTogether', 'fetch s mid out first h', 'fetch s mid out h first', 'dContinue'),
        ])

    def test_raw_state(self):
        self.check_mutations([
            ('SaveGate', 'SaveGate', 'kaSeq W M (kaIP', 'kaSeq W M (kaCS', 'kaTraces'),
            ('RestoreGate', 'RestoreGate', '(carry cf)', '(carry xFalse)', 'kpPopReady'),
            ('ModeGate', 'StartupMode', 'sys b04 m a', 'sys b03 m a', 'bzPagesRun'),
            ('VectorGate', 'EntryImage', 'b6a b00 b6a b00 be9 b29', 'b6a b00 b6a b00 be9 b28', 'kwVector0'),
            ('EntropyGate', 'EntropyGate', 'a b c d p n s m h (zero n)', 'a b c d n p s m h (zero n)', 'knRungetEntropy'),
            # These change a shared helper, not just one proof occurrence.
            ('SaveLayout', 'SaveGate', 'let dst := kDown', 'let dst := kUp', 'fspSaveLayout'),
            ('VectorLayout', 'VectorGate', 'kAddr W M e b52 b04', 'kAddr W M e b53 b04', 'kvlError'),
            ('GateEdges', 'GateEdges', 'kAddr W M e b30 b04', 'kAddr W M e b31 b04', 'keSysReady'),
        ], unique=False)

    def test_boot_progress(self):
        self.check_mutations([
            ('ColdPages', 'ColdPages', 'xZero)) xFalse xTrue cx)',
             'xZero)) xTrue xFalse cx)', 'cPages'),
            ('ColdGates', 'ColdGates', 'xZero))) xFalse xTrue cx)',
             'xZero))) xTrue xFalse cx)', 'cGates'),
            ('ColdLong', 'ColdLong', 'b70 b30 b12 b00))\n      (kLit',
             'b70 b30 b13 b00))\n      (kLit', 'cLong'),
            ('ColdBXLong', 'ColdBXLong', 'CToken W M get (narrow arg)',
             'CToken W M get arg', 'cBXLong'),
            ('ColdTarget', 'ColdTarget', 'cReturn) (xEnd W inc',
             'cReturn) (xEnd W (fun (x : W) => x)', 'cReturnPC'),
            ('ColdCall', 'ColdBoundary', 'kStore W M e m sp (kLit W M e cReturn)',
             'kStore W M e m sp (kLit W M e cSite)', 'cFrame'),
            ('ColdFinite', 'ColdFinite', 'cFin10 bfa bfc bc7 b05',
             'cFin10 bfb bfc bc7 b05', 'cTapeSetup'),
        ])

    def test_permission_choice(self):
        self.check_mutations([
            ('LimitBytes', 'LimitBytes', 'dec p7 Z', 'dec p6 Z', 'lScan8'),
            ('LimitMasks', 'LimitMasks', '=> need ok y1', '=> need ok x1', 'lPairs'),
            ('LimitPrefix', 'LimitPrefix', 'deny pc b n e', 'deny n b pc e', 'lResult'),
            ('LimitVisit', 'LimitVisit', 'fGuard W M e g (fAway W inc win) m bp sp',
             'fGuard W M e g (fAway W inc win) m sp bp', 'lMove'),
            ('LimitKernel', 'LimitKernel', 'run pick test e xId mid k finite',
             'run pick test e xId s k finite', 'lKernel'),
        ])

    def test_write_guards(self):
        self.check_mutations([
            ('PageFrame', 'PageFrame', 'RPut W M keep put ->\n      ok b04 (kgLit',
             'RPut W M keep put ->\n      ok b01 (kgLit', 'pageFrameSetup'),
            ('FrameBinary', 'Footprint', 'ok b08 (xAlu W M XTest e b01 bp',
             'ok b01 (xAlu W M XTest e b01 bp', 'fOpOK'),
            ('FrameEntry', 'Footprint', 'ok b08 (xAlu W M XTest e b02 sp',
             'ok b08 (xAlu W M XTest e b02 bp', 'fEnterBareOK'),
            ('FrameCall', 'Footprint', 'ok b08 (xAlu W M XTest e b02 sp',
             'ok b04 (xAlu W M XTest e b02 sp', 'fCall0OK'),
            # LEAVE/RET must not silently gain a store.
            ('ControlRows', 'ControlRows', 'xResult W M O e k m (xRd',
             'xResult W M O e k (xWr W M O e b08 m bp ax) (xRd', 'xReturnOK'),
            ('ModeFrame', 'ModeFrame', '(ok b04 di) ->', '(ok b04 si) ->', 'modeFramePages'),
            ('RandomFrame', 'RandomFrame', '(permit : ok b01 di), Q)',
             '(permit : ok b01 si), Q)', 'randomFrameentropyByte'),
            ('DispatchFrame', 'DispatchFrame', 'keep (out b20 a v)', 'keep a', 'dispatchFrameTrap'),
            ('SaveFrame', 'SaveFrame', 'ok b08 (kDown W M e cursor)',
             'ok b08 (kUp W M e cursor)', 'SaveFrameSys'),
        ])

    def check(self, path, *, kernel=False, script=CHECK, error=None):
        args = ['kernel', path] if kernel else ['linux', path, 'CloseProbe']
        result = subprocess.run(['bash', script, './form', *args], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout
        if error is None:
            self.assertEqual(result.returncode, 0, log)
            self.assertRegex(log, r'Form: checked [1-9]\d+ linked machine propositions\s*\Z')
        else:
            self.assertNotEqual(result.returncode, 0, log)
            self.assertNotIn(COUNT, log)
            self.assertIn(error, log)
            if error != PROOF:
                self.assertNotIn(PROOF, log)
        return log

    def flip(self, path, offset, mask=1, error=PROOF):
        data = bytearray(path.read_bytes())
        data[offset] ^= mask
        candidate = self.work / path.name
        candidate.write_bytes(data)
        self.check(candidate, kernel=path == KERNEL, error=error)

    def test_linux(self):
        self.check(LINUX)
        start, flags = locate(LINUX, 'fk_0_probe')
        data = LINUX.read_bytes()
        # Match the first raw call, jne and load32 with displacement in probe.
        for name, pattern, delta in [('call', '48 c7 c1 00 00 00 00 e8', 8),
                                     ('branch', '48 39 c8 0f 85', 5),
                                     ('load', '8b 40 04', 2)]:
            with self.subTest(name=name):
                self.flip(LINUX, data.index(bytes.fromhex(pattern), start, start + 128) + delta)
        self.assertEqual(data[flags], 5)
        self.flip(LINUX, flags, 2, 'invalid ELF load permissions or layout')

    def test_source(self):
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        source = self.work / 'CloseProbe.form'
        shutil.copyfile(CHECK.parent.parent / source.name, source)
        self.check(LINUX, script=script)
        text = source.read_text()
        self.assertEqual(text.count('const RANGE 436'), 1)
        source.write_text(text.replace('const RANGE 436', 'const RANGE 437'))
        self.check(LINUX, script=script, error=PROOF)

    def test_execution_contract(self):
        # These are well-typed changes to the calculus, not to quoted bytes.
        # The unchanged real artifact must no longer pass the linked gate.
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        shutil.copyfile(CHECK.parent.parent / 'CloseProbe.form', self.work / 'CloseProbe.form')
        self.check(LINUX, script=script)
        mutations = [
            ('LiveView', 'pc z di si dx cx r8 r9 xFalse', 'pc z di si dx cx r8 z xFalse'),
            ('LiveOperands', 'XReads xKeep (sCapture', 'XReads xDrop (sCapture'),
            ('FetchView', 'k (inc p)))', 'k p))'),
            ('TraceRun', 'r (xRun W M n e u s) t rest ->', 'r (xRun W M pc e u s) t rest ->'),
        ]
        for name, before, after in mutations:
            with self.subTest(root=name):
                file = script.parent / (name + '.form')
                body = file.read_text()
                self.assertEqual(body.count(before), 1)
                file.write_text(body.replace(before, after))
                self.check(LINUX, script=script, error=PROOF)
                file.write_text(body)
        # A false receipt tying this real row to an empty mask must fail
        # even when the bytes and the library themselves are unchanged.
        quote = script.parent / 'QuoteRows.awk'
        original = quote.read_text()
        pos = '    decision=guard'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '    guard="fNone"\n' + pos))
        self.check(LINUX, script=script, error=PROOF)
        # Keep the exact footprint, but give a decision for a different one.
        pos = '    emit("DReady "'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '    decision="lNone"\n' + pos))
        self.check(LINUX, script=script, error=PROOF)
        # The receipt cannot carry an arbitrary capability unrelated to
        # the live arguments, even with a correct guard and its decision.
        pos = '" d" substr(input,2)'
        self.assertEqual(original.count(pos), 1)
        quote.write_text(original.replace(pos, '" dId"'))
        self.check(LINUX, script=script, error=PROOF)
        quote.write_text(original)
        self.check(LINUX, script=script)

    def test_publisher(self):
        # Fail in the actual normal build, before it can use its first tool.
        src = self.work / CHECK.parent.parent
        script = src / 'build.sh'
        proofs = src / 'machine'
        shutil.copytree(CHECK.parent, proofs)
        for name in ('build.sh', 'Build.form'):
            shutil.copyfile(CHECK.parent.parent / name, src / name)
        shutil.copy2('form', self.work / 'form')
        (self.work / 'bootstrap').mkdir()
        shutil.copyfile('bootstrap/form.sha256', self.work / 'bootstrap/form.sha256')
        prior = self.work / KERNEL
        prior.parent.mkdir(parents=True)
        prior.write_bytes(b'prior build')

        def reject(message):
            p = subprocess.run(['bash', script, 'form-kernel'], cwd=self.work,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(p.returncode, 0, p.stdout)
            self.assertIn(message, p.stdout)
            self.assertEqual(prior.read_bytes(), b'prior build')
            self.assertEqual(list(prior.parent.iterdir()), [prior])

        def digest():
            items = [*sorted(proofs.glob('*.form')), *sorted(proofs.glob('*.awk')), proofs / 'check.sh']
            lines = (hashlib.sha256(f.read_bytes()).hexdigest() + '  ' + f.name + '\n' for f in items)
            return hashlib.sha256(''.join(lines).encode()).hexdigest()

        # The pin must authenticate ./form, not another matching file.
        # Check both supported serializations before the first invocation.
        manifest = self.work / 'bootstrap/form.sha256'
        original = manifest.read_bytes()
        host = hashlib.sha256((self.work / 'form').read_bytes()).hexdigest()
        other = hashlib.sha256(script.read_bytes()).hexdigest()
        for text in (other + '  scripts/kernel/build.sh', other, host + '  form\n' + other + '  scripts/kernel/build.sh'):
            manifest.write_text(text + '\n')
            reject('missing or mismatched form digest')

        pin = digest()
        law = proofs / 'EnterRows.form'
        text = law.read_text()
        law.unlink()
        for suffix in ('', '  form'):
            manifest.write_text(host + suffix + '\n')
            reject('missing or changed machine evidence')
        manifest.write_bytes(original)
        law.write_text(text.replace('x4 b55 b48 b89 be5', 'x4 b56 b48 b89 be5'))
        reject('missing or changed machine evidence')
        # Acknowledging a new hash in the fixture cannot make the wrong
        # PUSH operand prove that it saved BP.
        self.assertIn(pin, script.read_text())
        script.write_text(script.read_text().replace(pin, digest()))
        reject(PROOF)

    def test_stack_receipts(self):
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        for src in CHECK.parent.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)
        # Match a larger kernelStart declaration and a real SUB rsp,imm32.
        # Adding unused slots changes no other offsets, but the entire
        # call tree below this entry now exceeds the fresh-root budget.
        source = self.work / 'Supervisor.form'
        original = source.read_text()
        start = original.index('proc kernelStart mbi\n')
        at = original.index('msg = addr banner\n', start)
        extra = 94
        locals_ = ''.join('local ' + ' '.join(f'pad{i}' for i in range(k, min(k+10, extra)))
                          + '\n' for k in range(0, extra, 10))
        source.write_text(original[:at] + locals_ + original[at:])
        off, _ = locate(KERNEL, 'fk_1_kernelStart')
        data = bytearray(KERNEL.read_bytes())
        self.assertEqual(data[off:off+7], bytes.fromhex('55 48 89 e5 48 81 ec'))
        size, = struct.unpack_from('<I', data, off+7)
        struct.pack_into('<I', data, off+7, size + 8 * extra)
        candidate = self.work / KERNEL.name
        candidate.write_bytes(data)
        self.check(candidate, kernel=True, script=script, error='price inequality')
        source.write_text(original)

        # No code changed. A bad or incomplete claim generator must not
        # turn a real valid instruction certificate into a resource proof.
        quote = script.parent / 'QuoteStack.awk'
        text = quote.read_text()
        for old, new, error in [
            ('print "Bound" bound,x', 'if (kind!="ZVisit") print "Bound" bound,x', 'stack missing'),
            ('? "zIdleCost"', '? "zOne"', 'stack service cost'),
            ('225-zFee[name]', '224-zFee[name]', PROOF),
        ]:
            with self.subTest(claim=old):
                self.assertEqual(text.count(old), 1)
                quote.write_text(text.replace(old, new))
                log = self.check(KERNEL, kernel=True, script=script, error=error)
                if error == PROOF:
                    self.assertIn('declaration Weigh1 failed type checking', log)
        quote.write_text(text)
        execution = script.parent / 'StackExecution.form'
        stem, _ = execution.read_text().split('theorem zActivate ')
        execution.write_text(stem)
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: StackExecution.zActivate')

    def test_entry_receipt(self):
        # Preserve lengths and edit the source AND the ELF identically.
        # Even a correct translation of the wrong message must not
        # satisfy the independent startup postcondition.
        script = self.work / 'machine' / CHECK.name
        shutil.copytree(CHECK.parent, script.parent)
        for src in CHECK.parent.parent.glob('*.form'):
            shutil.copyfile(src, self.work / src.name)
        source = self.work / 'Supervisor.form'
        original = source.read_text()
        candidate = self.work / KERNEL.name
        for symbol, text in [('banner', 'Form Kernel: x86_64'),
                             ('setupError', 'Form Kernel: invalid boot data')]:
            with self.subTest(symbol=symbol):
                off, _ = locate(KERNEL, symbol)
                data = bytearray(KERNEL.read_bytes())
                self.assertEqual(data[off:off + len(text) + 1], text.encode() + b'\0')
                self.assertEqual(original.count(text), 1)
                altered = 'f' + text[1:]
                data[off:off + len(text)] = altered.encode()
                candidate.write_bytes(data)
                source.write_text(original.replace(text, altered))
                log = self.check(candidate, kernel=True, script=script, error=PROOF)
                self.assertIn('declaration started failed type checking', log)
        source.write_text(original)
        # Keep all 16 code and 20 address proofs, but omit their final
        # application. A valid but incomplete module cannot authorize it.
        quote = script.parent / 'QuoteHead.awk'
        lines = quote.read_text().splitlines(keepends=True)
        marker = 'print "theorem verifiedStart :'
        self.assertEqual(sum(marker in line for line in lines), 1)
        quote.write_text(''.join(line for line in lines if marker not in line))
        self.check(KERNEL, kernel=True, script=script,
                   error='incomplete machine evidence: Brought.verifiedStart')

    def test_boot_target(self):
        # Keep the real instruction intact. A bad destination in the
        # launch assertion itself must also be rejected, even though
        # all single-instruction and opcode checks can still succeed.
        ret, _ = locate(KERNEL, 'bootFatal')
        code = KERNEL.read_bytes()[ret - 5:ret]
        self.assertEqual(code[0], 0xe8)
        self.assertEqual(code[3:], bytes(2))
        symbols = subprocess.check_output(['nm', '-n', KERNEL], text=True).splitlines()

        def address(name):
            value, = [int(line.split()[0], 16) for line in symbols if line.endswith(' ' + name)]
            return value

        def tape(data):
            return f'(x{len(data)} ' + ' '.join(f'b{x:02x}' for x in data) + ')'

        def word(x):
            return tape(struct.pack('<Q', x))

        after = address('bootFatal')
        target = address('fk_1_kernelStart')
        claim = ('import ColdLink\n\n'
                 f'theorem arrived : CLaunched {word(after - 5)} {tape(code)} '
                 f'{word(after)} {word(target)} := cLaunch b{code[1]:02x} b{code[2]:02x}\n')
        (self.work / 'Arrive.form').write_text(claim)
        self.check_mutations([('Arrive', 'Arrive', word(target), word(target + 1), 'arrived')])

    def test_kernel(self):
        log = self.check(KERNEL, kernel=True)
        self.assertIn('Form: checked loaded console strings and entry handoff', log)
        # Check the complete file-backed PF_R|PF_X segment, not the sum
        # of overlapping decoder views or just the generated region.
        data = KERNEL.read_bytes()
        offset, = struct.unpack_from('<I', data, 28)
        stride, count = struct.unpack_from('<HH', data, 42)
        headers = [struct.unpack_from('<8I', data, offset + i * stride) for i in range(count)]
        size, = [h[4] for h in headers if h[0] == 1 and h[6] == 5]
        self.assertIn(f'Form: checked placement of {size} executable bytes ', log)
        vectors, _ = locate(KERNEL, 'bootVectors')
        gdt, _ = locate(KERNEL, 'bootGDT')
        self.assertEqual(KERNEL.read_bytes()[vectors:vectors + 4], b'\x6a\0\x6a\0')
        after, _ = locate(KERNEL, 'bootFatal')
        self.flip(KERNEL, after - 4)  # first CALL displacement
        self.flip(KERNEL, vectors + 3)  # pushed vector number
        self.flip(KERNEL, gdt + 8 + 5)  # kernel code descriptor access byte


if __name__ == '__main__':
    unittest.main()
