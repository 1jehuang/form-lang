"""Build native layout probes from an Emit.lean output directory, without editing the driver."""
import os
from pathlib import Path
import re
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = here.parent
if len(sys.argv) < 3:
    sys.exit('usage: python3 run.py EMIT_DIRECTORY WORDS [WORDS ...]')
emitted = Path(sys.argv[1]).resolve()
native = (emitted / 'native.s').read_text()
revision = 'a46a1e33a5e936feb23770f5fc78df7632940d59'


def pinned(path):
    return check_output(['git', 'show', f'{revision}:experiments/levenshtein/{path}'], cwd=root, text=True)


source = pinned('bench.cpp')
headers, body = source.split('using namespace std;', 1)
body = body.split('void tests()')[0]
body = body.replace('#include "symmetry/cyclic.hpp"', pinned('symmetry/cyclic.hpp'))
body = body.replace('#include "intrinsics.hpp"', pinned('intrinsics.hpp'))
body = re.sub(r'^  (?:Pair|Triple|Quad|Sweep) (?:sys|asm)_.*\n|^  Row .*\n', '', body, flags=re.M)
body = re.sub('constexpr Kernel sysCode.*?static_assert\\(independent_surfaces\\(\\)\\);', '', body, flags=re.S)


def offset_driver(code):
    # Preserve lengths, pattern bytes and unary handling. Only the sweep text changes.
    code = code.replace('void short_batch(', 'void short_batch(const vector<string_view>& encoded, ')
    code = code.replace('bool cyclic(', 'bool cyclic(const vector<string_view>& encoded, ')
    code = code.replace('cyclic(w,i,', 'cyclic(encoded,w,i,')
    code = code.replace('subseq>(w,i,width', 'subseq>(encoded,w,i,width')
    head, tail = code.split('void short_batch(')
    tail = re.sub(r'w\[(j(?:\+\d)?|at\(3\*streams\+1\+t\))\]\.data\(\)', r'encoded[\1].data()', tail)
    tail = tail.replace('text + w[j].size()', 'text + 2*w[j].size()').replace('text[0]+len','text[0]+2*len')
    tail = tail.replace('vector<Delta> carry', '''size_t bytes = 0;
  for (auto& s : w) bytes += s.size();
  auto storage = make_unique_for_overwrite<uint16_t[]>(bytes);
  vector<string_view> encoded;
  encoded.reserve(w.size());
  uint16_t* dst = storage.get();
  for (auto& s : w) {
    encoded.emplace_back(reinterpret_cast<const char*>(dst), 2*s.size());
    for (size_t j=0; j<s.size(); ++j) dst[j] = (unsigned char)s[j] * 32;
    dst += s.size();
  }
  vector<Delta> carry''')
    return head + 'void short_batch(' + tail


def compact_driver(code):
    # Store 4*rank in a byte, then use scale 8 for a 32-byte vector lookup.
    code = code.replace('array<Lanes, 256>', 'array<Lanes, 64>')
    code = code.replace('Results drive(const Words& w, const Kernel& kernel) {', '''Results drive(const Words& input, const Kernel& kernel) {
  Words w = input;
  array<int,256> ranks;
  ranks.fill(-1);
  int next = 0;
  for (auto& s : w) for (char& c : s) {
    auto& rank = ranks[(unsigned char)c];
    if (rank == -1) {
      if (next == 64) return baseline::drive<false,true,true,4,false,baseline::Ring::automatic>(input,baseline::nativeCode);
      rank = next++;
    }
    c = char(rank*4);
  }''')
    return re.sub(r'\[\(unsigned char\)((?:old|s)\[.\])\]', r'[(unsigned char)\1 >> 2]', code)


def byte_driver(code):
    code = code.replace('narrow ? 16', 'narrow ? 32').replace('n > 8 ? 16', 'n > 16 ? 8 : n > 8 ? 16')
    code = code.replace('if (width > 8) short_batch', '''if (width > 16) short_batch<uint8_t,limit,subseq>(w,i,width,byteCode,out);
      else if (width > 8) short_batch''')
    table = code[code.index('constexpr Kernel nativeCode'):].split(';')[0]
    extra = '\n'.join(f'extern "C" {kind} {name}_short8;' for kind, name in
                      zip(('Sweep','Pair','Triple','Quad'), ('lev','pair','triple','quad')))
    return code.replace(table+';', table+';\n'+extra+'\n'+table.replace('nativeCode','byteCode').replace('short16','short8')+';')


def variant(name):
    asm, code = native, body
    aliases = ''
    if name in ('ascii', 'lanes'):
        # Use the same machine-code addresses for all unmodified sweeps.
        for symbol in re.findall(r'^\.globl (\w+)$', native, re.M):
            aliases += f'.globl {name}_{symbol}\n.set {name}_{symbol}, baseline_{symbol}\n'
        asm = ''
    if name in ('offset', 'compact'):
        assert asm.count('shl eax, 5\n') == 60
        asm = asm.replace('shl eax, 5\n', '')
        if name == 'offset':
            asm = re.sub(r'inc (r\w+)', r'add \1, 2', asm.replace('byte ptr', 'word ptr'))
            code = offset_driver(code)
        else:
            asm = asm.replace('rdx+rax]', 'rdx+rax*8]')
            code = compact_driver(code)
    if name == 'ascii':
        code = code.replace('array<Lanes, 256>', 'array<Lanes, 128>')
        code = code.replace('vector<Delta> carry', '''unsigned char flags = 0;
  for (auto& s : w) for (unsigned char c : s) flags |= c;
  if (flags & 128) return baseline::drive<false,true,true,4,false,baseline::Ring::automatic>(w,baseline::nativeCode);
  vector<Delta> carry''')
    if name == 'lanes':
        short = [s for s in native.split('.p2align 5\n') if s.splitlines()[0].endswith('_short16')]
        assert len(short) == 4
        for s in short:
            # Doubling via vpaddb is a lane-local left shift. No outgoing carry.
            assert s.count('vpaddw') == 3*s.count('movzx')
            asm += '.p2align 5\n' + s.replace('short16','short8').replace('vpaddw','vpaddb').replace('vpsrlw ymm14, ymm15, 15\n','')
        code = byte_driver(code)
    def rename(text):
        return re.sub(r'\b(lev|pair|triple|quad)_(first|next|short)', name+r'_\1_\2', text)
    return aliases+rename(asm), 'namespace '+name+' {\n'+rename(code)+'\n}\n'


with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
    d = Path(tmp)
    assembly, drivers = zip(*(variant(name) for name in ('baseline','offset','compact','ascii','lanes')))
    (d/'probe.s').write_text('\n'.join(assembly))
    includes = '#include <immintrin.h>\n#include <memory>\n#include <string_view>\nusing namespace std;\n'
    (d/'probe.cpp').write_text(headers + includes + ''.join(drivers) + (here/'measure.hpp').read_text())
    run([os.getenv('CXX','g++'), '-std=c++20', '-O3', '-mavx2', '-mpopcnt', '-Wl,-z,noexecstack',
         d/'probe.cpp', d/'probe.s', '-o', d/'probe'], check=True)
    run(['taskset','-c','0',d/'probe',*sys.argv[2:]], check=True)
