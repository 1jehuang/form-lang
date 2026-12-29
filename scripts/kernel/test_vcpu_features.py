"""KVM CPUID selection: run the checked cut on synthetic tables and test real guests."""
import fcntl
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KERNEL = ROOT / '.lake/serverless/form-kernel'
RDRAND = 1 << 30
V2 = sum(1 << bit for bit in (0, 9, 13, 19, 20, 23))

# Only the two KVM ioctls are simulated. No /dev/kvm access, actual vCPU or
# publishing here. Run the checked implementation with a synthetic runPolicy.
TABLE = r'''
#include <assert.h>
#include <linux/kvm.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>

uint64_t runPolicy[3];
extern uint64_t vrFeatures(uint64_t, uint64_t, uint64_t);
static uint32_t basic, ext, edx, seen;
static unsigned sets, gets, fault;
static const uint32_t bits[] = {0, 9, 13, 19, 20, 23};
#define RAND (1u << 30)

uint64_t fk_5_runSys(uint64_t fd, uint64_t cmd, struct kvm_cpuid2 *data,
                     uint64_t zero, uint64_t number) {
    assert(!zero && number == 16 && !data->padding);
    struct kvm_cpuid_entry2 *e = data->entries;
    if (cmd == KVM_GET_SUPPORTED_CPUID) {
        assert(fd == 7 && data->nent == 256 && !gets++ && !sets);
        // Reordered source leaves with an ignored AVX2-bearing leaf 7.
        data->nent = 5;
        e[0] = (struct kvm_cpuid_entry2){.function=0x80000001, .ecx=ext, .edx=~0u};
        e[1] = (struct kvm_cpuid_entry2){.function=7, .ebx=~0u};
        e[2] = (struct kvm_cpuid_entry2){.function=1, .ebx=0xffff08ff, .ecx=basic, .edx=edx};
        e[3] = (struct kvm_cpuid_entry2){.function=0x80000000, .eax=0x8000000a};
        e[4] = (struct kvm_cpuid_entry2){.eax=7};
        if (fault == 1) e[2].flags = 1;
        if (fault == 2) e[1] = e[0];
        if (fault == 3) e[0].index = 1;
        if (fault == 4) e[0].edx &= ~(1u << 20);
        if (fault == 5) data->nent--;
        if (fault == 6) data->nent = 257;
        return fault == 7;
    }
    assert(cmd == KVM_SET_CPUID2 && fd == 8 && data->nent == 4 && gets == 1 && !sets++);
    struct kvm_cpuid_entry2 want[4] = {
        {.eax=1}, {.function=1, .ebx=0x800, .ecx=seen, .edx=edx & 0x078bfbff},
        {.function=0x80000000, .eax=0x80000001},
        {.function=0x80000001, .ecx=ext & 1, .edx=0x20100800}};
    if (runPolicy[2] > 1) {
        want[1].ebx |= (1u << 24) | (2u << 16);
        want[1].edx |= (1u << 28);
    }
    assert(!memcmp(e, want, sizeof want));
    return fault == 8;
}

static void run(unsigned cpus, unsigned install, unsigned success) {
    gets = sets = 0;
    runPolicy[2] = cpus;
    assert(vrFeatures(7, 8, cpus - 1) == success && gets == 1 && sets == install);
}
int main(void) {
    uint32_t opt = 0;
    for (int i = 0; i < 6; i++) opt |= 1u << bits[i];
    edx = ~0u;
    for (int mask = 0; mask < 128; mask++) {
        seen = RAND;
        for (int i = 0; i < 6; i++) if (mask & (1 << i)) seen |= 1u << bits[i];
        // Set every disallowed bit too. Reusing one destination detects
        // stale bits when switching to a less capable table.
        basic = seen | ~(opt | RAND);
        ext = ~1u | (mask >> 6);
        run(1, 1, 1);
        run(2, 1, 1);
        basic &= ~RAND;
        run(1, 0, 0);
    }
    basic = seen;
    for (int i = 24; i <= 26; i++) { edx = ~(1u << i); run(1, 0, 0); }
    edx = ~0u;
    for (fault = 1; fault <= 8; fault++) run(1, fault == 8, 0);
    puts("128 subsets, BSP and AP, missing RDRAND and 11 failure paths");
}
'''

# An x86-64 baseline binary, not a compiler -march=native probe. Only execute
# instructions advertised in these leaves. Check their effects after a yield.
PROBE = r'''
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    unsigned a,b,c,d,limit,ext,hi;
    __cpuid(0,limit,b,c,d);
    __cpuid(0x80000000,hi,b,c,d);
    __cpuid(0x80000001,a,b,ext,d);
    __cpuid(1,a,b,c,d);
    printf("%08x %08x %08x %08x\n", limit,hi,c,ext);
    if (c & bit_POPCNT) {
        unsigned n;
        __asm__ volatile("popcnt %1,%0" : "=r"(n) : "r"(0x80100108u) : "cc");
        CHECK(n == 4);
    }
    if (c & bit_CMPXCHG16B) {
        _Alignas(16) uint64_t pair[2] = {1,2};
        uint64_t low=1, high=2;
        __asm__ volatile("lock cmpxchg16b %0" : "+m"(pair), "+a"(low), "+d"(high)
                         : "b"(3UL), "c"(4UL) : "cc");
        CHECK(pair[0] == 3 && pair[1] == 4);
    }
    if (ext & 1) {
        unsigned short flags;
        __asm__ volatile("sahf; lahf" : "=a"(flags) : "0"((unsigned short)0x4500) : "cc");
        CHECK((flags >> 8) == 0x47);
    }
    unsigned simd = bit_SSE3 | bit_SSSE3 | bit_SSE4_1 | bit_SSE4_2;
    if ((c & simd) == simd) {
        int32_t input[4] = {-3, 2, 0, 0}, result[4];
        long rc;
        __asm__ volatile(
            "movddup %[in],%%xmm13; pabsd %%xmm13,%%xmm13; pmulld %%xmm13,%%xmm13;"
            "syscall; movdqu %%xmm13,%[out]; pxor %%xmm12,%%xmm12;"
            "pcmpgtq %%xmm12,%%xmm13; pmovmskb %%xmm13,%[mask]"
            : [out] "=m"(result), [mask] "=r"(a), "=a"(rc)
            : [in] "m"(input), "a"((long)SYS_sched_yield)
            : "xmm12", "xmm13", "rcx", "r11", "cc", "memory");
        CHECK(!rc && a == 65535 && result[0] == 9 && result[1] == 4 &&
              result[2] == 9 && result[3] == 4);
    }
    puts("features ok");
}
'''


def supported():
    # Read-only capability query on the KVM system fd. No KVM_SET_CPUID2.
    buf = bytearray(8 + 256 * 40)
    struct.pack_into('<I', buf, 0, 256)
    with open('/dev/kvm', 'rb', buffering=0) as fd:
        fcntl.ioctl(fd, 0xc008ae05, buf, True)
    count, = struct.unpack_from('<Q', buf)
    if count > 256:
        raise ValueError('oversized CPUID table')
    values = {}
    for i in range(count):
        fn, index, flags, _, _, ecx = struct.unpack_from('<6I', buf, 8 + 40*i)
        if fn in (1, 0x80000001):
            if flags or index or fn in values:
                raise ValueError('ambiguous leaf')
            values[fn] = ecx
    return values[1] & (V2 | RDRAND), values[0x80000001] & 1


class CpuFeatures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def compile(self, src, *extras):
        exe = self.work / 'probe'
        subprocess.run(['cc', '-O2', '-march=x86-64', '-Wall', '-Werror', '-no-pie',
                        *extras, '-x', 'c', '-', '-o', exe], cwd=self.work,
                       input=src.encode(), timeout=30, check=True)
        return exe

    def test_supported_tables(self):
        # Use exactly the 48-module reviewed launcher profile, not an alternate
        # version of Vcpu.form or a stand-alone unverified lowering.
        directory = self.work / 'src'
        directory.mkdir()
        for row in (HERE / 'tenant/launcher.sha256').read_text().splitlines():
            pin, path = row.split()
            data = (ROOT / path).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), pin)
            with (directory / Path(path).name).open('xb') as f:
                f.write(data)
        text = (directory / 'BanksProfile.form').read_bytes()
        modules = re.findall(rb'^module (\w+) ', text, re.M)
        self.assertEqual(len(modules), 48)
        contract, = re.findall(rb'^contract ([a-f0-9]{64})$', text, re.M)
        request = f'2:{hashlib.sha256(text).hexdigest()}:{contract.decode()} ' + b' '.join(modules).decode()
        job = subprocess.run([ROOT / 'form', '--assembly-set', '--architecture', request,
                              directory / 'RunHost.form', '.'], cwd=self.work,
                             capture_output=True, timeout=600)
        self.assertEqual(job.returncode, 0, (job.stderr, job.stdout[-512:]))
        for name in (b'ArchLaw_lpvCpuMask', b'ArchFlow_vrFeatures_dispatch'):
            self.assertIn(b'checked ' + name + b' by term', job.stdout.splitlines())
        result = subprocess.check_output([self.compile(TABLE, 'Vcpu.s', '-Wl,-z,noexecstack')],
                                         cwd=self.work, timeout=10)
        self.assertEqual(result, b'128 subsets, BSP and AP, missing RDRAND and 11 failure paths\n')

    def test_guests(self):
        probe = self.compile(PROBE)
        basic, extended = supported()
        self.assertTrue(basic & RDRAND)
        for mode, cpus in (('kvm', 1), ('kvm', 2), ('tcg', 1)):
            with self.subTest(mode=mode, cpus=cpus):
                job = subprocess.run([KERNEL, '--' + mode, '--report', '--memory', '256',
                                      '--cpus', str(cpus), '--elf', '/features', probe,
                                      '--', '/features'], cwd=self.work, input=b'',
                                     capture_output=True, timeout=60)
                self.assertEqual((job.returncode, job.stderr), (0, b''), job.stdout)
                match = re.fullmatch(rb'Form Kernel: x86_64\n([a-f0-9 ]+)\nfeatures ok\n'
                                     rb'\nForm Kernel: exit 0x0 \n', job.stdout)
                self.assertIsNotNone(match, job.stdout)
                low, high, ecx, long = [int(x, 16) for x in match[1].split()]
                if mode == 'kvm':
                    self.assertEqual((low, high, ecx, long), (1, 0x80000001, basic, extended))
                else:
                    self.assertEqual((ecx & V2, long & 1), (V2, 1))


if __name__ == '__main__':
    unittest.main()
