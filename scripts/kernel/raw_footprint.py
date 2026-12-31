"""Independent audit of expanded architecture-2 raw assembly, not a verifier.

Tags describe explicit effects on successful execution, not timings or bounds.
Register operations i, address e, branch j/q, call c, return t, divide v.
Data reads 1/2/4/8, stores a/b/d/h, stack slots r/w, qword RMW m/u
(data/stack), push p, pop o, memory push P, stack adjust S, pivot N or W
(from stack). D/T descriptor reads 6/10, F/G FP write/read 512, y/Y read/store 32.
M/B/Q/R/O repeat copy bytes/store bytes/store qwords/scan qwords/output bytes
for actual completed count. I/3/U/5/V port in8/in32/out8/out16/out32. K environment, A
indirect call, J far or indirect jump, L iretq (five words), x/X syscall/sysret, H halt,
C push word (2), E stack GDTR read (10), k same-privilege far return
(stack read 16, branch and world), Z invalid opcode. Faults, interrupts and world responses remain external.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
# Deliberately finite: new operand forms require review, even for known opcodes.
EFFECTS = {}


def add(bits, tag, lines, effects=EFFECTS):
    for line in lines.splitlines():
        if (bits, line) in effects:
            raise ValueError(f'ambiguous instruction: {line}')
        effects[bits, line] = tag


DIRECTIVES = set(""".balign 16
.balign 4
.balign 4096
.balign 8
.bss
.data
.globl _start
.globl bootDir
.globl bootHigh
.globl bootLeaves
.globl bootLow
.globl bootMap
.globl bootRoot
.globl bootStack
.globl cpuSignature
.globl efi_main
.globl fk_0_kClock
.globl fk_0_kGetFS
.globl fk_0_kGetGS
.globl fk_0_kIdle
.globl fk_0_kRoot
.globl fk_0_readFault
.globl fk_0_tenantIdle
.globl fk_1_burstBytes
.globl fk_1_kEnter
.globl fk_1_kHalt
.globl fk_1_kInvalidate
.globl fk_1_kLoadFP
.globl fk_1_kSaveFP
.globl fk_1_kSetFS
.globl fk_1_kSetGS
.globl fk_1_kSwitch
.globl fk_1_putByte
.globl fk_1_wallRead
.globl fk_1_tenantClose
.globl fk_2_fpRawRead
.globl fk_2_fpRawWrite
.globl fk_2_getEntropy
.globl fk_3_debugBytes
.globl fk_3_fpOnStack
.globl fk_3_kCopy
.globl fk_3_kFill
.globl fk_3_kPrefix
.globl fk_3_kSetWords
.globl fk_3_tenantRead
.globl fk_3_tenantWrite
.globl fk_4_bindIO
.globl form_copy_from_user
.long 0x1badb002,3,0xe4524ffb
.long 0x1f80
.long userDone - (userTable + 4)
.long userLoad - (userTable + 0)
.quad 0
.quad 0,0x00af9a000000ffff,0x00cf92000000ffff
.quad 0x0000890000000067,0
.quad 0x00cff2000000ffff,0x00affa000000ffff
.quad bootGDT
.quad bootIDT
.quad reply
.text
.word 527
.word 55
.zero 104
.zero 12 - 8
.zero 12288
.zero 256
.zero 262144
.zero 32
.zero 4096
.zero 528
.zero 65536
.zero 8192""".splitlines())
add(32, "D", """lgdt bootGDTR""")
add(32, "J", """ljmp $8,$bootLong""")
add(32, "K", """cli
mov %cr0,%eax
mov %eax,%cr0
mov %eax,%cr3
mov %eax,%cr4
rdmsr
wrmsr""")
add(32, "d", """mov %eax,(%edi)
mov %edx,4(%edi)
movl $0x80000000,4(%edi)
movl $0x80000000,bootMap+12
movl $0x80000000,bootMap+4
movl $bootDir+7,bootLow
movl $bootHigh+3,bootRoot+2048
movl $bootLeaves+3,bootDir
movl $bootLeaves+3,bootMap
movl $bootLeaves+4099,bootDir+8
movl $bootLeaves+4099,bootMap+8
movl $bootLow+7,bootRoot
movl $bootMap+3,bootHigh
movl $bootMap+4099,bootHigh+8
movl $bootMap+8195,bootHigh+16""")
add(32, "e", """lea 1(%esi),%eax""")
add(32, "i", """add $0x200000,%eax
add $4096,%esi
add $8,%edi
and $0xfffffff3,%eax
cld
cmp $0x100000,%esi
cmp $__fk_ro,%esi
cmp $__fk_rw,%esi
mov $0x400083,%eax
mov $0x630,%eax
mov $0x80000000,%edx
mov $0xc0000080,%ecx
mov $1024,%ecx
mov $1534,%ecx
mov $bootLeaves,%edi
mov $bootMap+16,%edi
mov $bootRoot,%eax
or $0x80010023,%eax
or $0x901,%eax
or $2,%eax
xor %edx,%edx
xor %esi,%esi""")
add(32, "j", """jmp bootLeafStore""")
add(32, "q", """jae bootLeafData
jb bootLeafStore
loop bootLeaf
loop bootPages""")
add(64, "4", """ldmxcsr bootMX""")
add(64, "8", """mov (%rsi), %rax
movq replyAddress(%rip),%rax""")
add(64, "A", """call *%rdi""")
add(64, "B", """rep stosb""")
add(64, "F", """fxsave64 (%rdi)""")
add(64, "G", """fxrstor64 (%rdi)""")
add(64, "H", """hlt""")
add(64, "I", """inb $0x71,%al""")
add(64, "K", """cli
cpuid
fninit
invlpg (%rdi)
ltr %ax
mov %ax,%ds
mov %ax,%es
mov %ax,%fs
mov %ax,%gs
mov %ax,%ss
mov %cr2,%rax
mov %cr3,%rax
mov %rdi,%cr3
rdmsr
rdrand %rax
rdtsc
sti
wrmsr""")
add(64, "L", """iretq""")
add(64, "M", """rep movsb""")
add(64, "N", """mov $bootStack+262144,%esp
mov %rdi,%rsp""")
add(64, "O", """rep outsb""")
add(64, "P", """pushq bootUserSP""")
add(64, "Q", """rep stosq""")
add(64, "R", """repe scasq""")
add(64, "S", """add $16,%rsp
addq $40,%rsp
addq $8,%rsp
sub $8,%rsp
subq $40,%rsp
subq $8,%rsp""")
add(64, "T", """lidt bootIDTR""")
add(64, "U", """out %al,$0xe9
out %al,$160
out %al,$161
out %al,$32
out %al,$33
out %al,$64
out %al,$67
outb %al,$0x70""")
add(64, "V", """out %eax,$0xe8
out %eax,$0xf4""")
add(64, "W", """mov 160-120(%rsp),%rsp
mov 8(%rsp),%rsp""")
add(64, "X", """sysretq""")
add(64, "Y", """vmovdqu %ymm3,(%rdi)""")
add(64, "Z", """ud2""")
add(64, "a", """mov %al,(%rdi)
mov %al,bootDesc+4""")
add(64, "b", """mov %ax,(%rdi)
mov %ax,bootDesc+2
mov %dx,6(%rdi)
movw $104,bootTSS+102""")
add(64, "c", """call fk_0_relay
call fk_1_inspect
call fk_2_bindMain
call fk_2_tenantMain
call fk_2_fpDispatch
call fk_2_fpMain
call form_page
call kernelStart
call kernelTrap""")
add(64, "d", """movl $0x8e000008,2(%rdi)""")
add(64, "e", """lea (%rdi,%r8), %rdi
lea (%rsi,%r8), %rsi
lea 8(%rsp),%rsi
leaq 16(%rsi),%r9
leaq 24(%rsi),%rax
leaq 8(%rsi),%r8
leaq message(%rip),%rax
leaq snapshot(%rip),%rax""")
add(64, "h", """mov %rax, (%rdi)
mov %rsp,bootTSS+4
mov %rsp,bootUserSP""")
add(64, "i", """add $16,%eax
add $16,%edi
clc
cld
cmova %edx,%eax
cmp $256,%r12
cmp %edx,%eax
cmp %rdx,%r15
dec %rsi
inc %eax
inc %ecx
inc %rcx
inc %rdi
mov $0x130008,%edx
mov $0xc0000081,%ecx
mov $0xc0000084,%ecx
mov $0xc0000100,%ecx
mov $0xc0000101,%ecx
mov $0xe9,%edx
mov $0xffffffff,%eax
mov $1,%al
mov $1,%eax
mov $3,%eax
mov $7,%eax
mov $1,%edx
mov $1,%edi
mov $10,%ecx
mov $126,%edx
mov $127,%edi
mov $156,%al
mov $16,%eax
mov $17,%al
mov $2,%al
mov $254,%al
mov $255,%al
mov $3,%al
mov $32,%al
mov $33,%ecx
mov $4,%al
mov $40,%al
mov $40,%eax
mov $46,%al
mov $52,%al
mov $60,%eax
mov $8,%ecx
mov $bootIDT,%edi
mov $bootSys,%eax
mov $bootTSS,%eax
mov $bootVectors,%eax
mov %eax,%edx
mov %ebx,%ebx
mov %edi,%eax
mov %edx,%eax
mov %edx,%ecx
mov %esi,%eax
mov %rax,%rdi
mov %rbx,%rdi
mov %rcx,%rax
mov %rcx,%rdx
mov %rdi,%rax
mov %rdi,%rdx
mov %rdi,%rsi
mov %rdx, %rax
mov %rdx,%rax
mov %rdx,%rcx
mov %rdx,%rsi
mov %rsi,%rax
mov %rsi,%rcx
mov %rsi,%rdi
mov %rsi,%rdx
mov %rsp,%r11
mov %rsp,%rdi
movabs $1, %r9
movabs $8, %r8
movl $1,%eax
movq %rdx,%rdi
movq %rsi,%rcx
movzbl %dil,%eax
or %rdx,%rax
orq %rdx,%rax
shl $32,%rdx
shlq $32,%rdx
shr $16,%eax
shr $16,%edx
shr $32,%rdx
shr $47,%rax
shr $8,%eax
shr $8,%rax
stc
sub %r9, %rdx
sub %rcx,%rax
test $0x40000000,%ecx
test $~0xad7,%r15
test %rdx, %rdx
test %rsi,%rsi
testl %eax,%eax
vpandn %ymm0,%ymm1,%ymm0
vpandn %ymm2,%ymm0,%ymm3
vpandn %ymm2,%ymm1,%ymm1
xor %eax,%eax
xor %esi,%esi
xor %edi,%edi
xor %edx,%edx
xor %r10d,%r10d
xor %r12d,%r12d
xorl %eax,%eax
xorl %ecx,%ecx""")
add(64, "j", """jmp bootIret
jmp bootJoin
jmp bootPop
jmp bootStop
jmp bootTrap
jmp bootValidate
jmp entropyWord
jmp fk_1_kHalt
jmp fk_4_mapSummary
jmp kSetBase
{disp32} jmp userLoop""")
add(64, "m", """incq arena+32(%rip)""")
add(64, "o", """pop %r10
pop %r11
pop %r12
pop %r13
pop %r14
pop %r15
pop %r8
pop %r9
pop %rax
pop %rbp
pop %rbx
pop %rcx
pop %rdi
pop %rdx
pop %rsi
popq %rbx
popq %rdi
popq %rsi""")
add(64, "p", """push %r10
push %r11
push %r12
push %r13
push %r14
push %r15
push %r8
push %r9
push %rax
push %rbp
push %rbx
push %rcx
push %rdi
push %rdx
push %rsi
pushq $0
pushq $1
pushq $10
pushq $11
pushq $12
pushq $13
pushq $14
pushq $15
pushq $16
pushq $17
pushq $18
pushq $19
pushq $2
pushq $20
pushq $21
pushq $22
pushq $23
pushq $24
pushq $25
pushq $256
pushq $26
pushq $27
pushq $28
pushq $29
pushq $3
pushq $30
pushq $31
pushq $32
pushq $35
pushq $4
pushq $5
pushq $6
pushq $7
pushq $8
pushq $9
pushq %rbx
pushq %rdi
pushq %rsi""")
add(64, "q", """jc entropyHave
je kPrefixDone
jnc bootSlowReturn
jne bootDispatch
jne bootFatal
jne bootIret
jne bootSnapshot
jnz bootFatal
jnz bootIret
jz entropyBad
jz entropyOK
jz noSignature
loop bootGate
loop entropyByte
loop entropyTry
{disp32} jz userDone""")
add(64, "r", """cmp 136(%rsp),%r13
cmp 152(%rsp),%r15
cmp 160(%rsp),%r14
cmp 32(%rsp),%r15
cmp 96(%rsp),%r13
cmpq $15,112(%rsp)
cmpq $256,120(%rsp)
cmpq $32,120(%rsp)
cmpq $35,144(%rsp)
cmpq $8,144(%rsp)
mov (%rsp),%rdi
mov 0(%rsp),%rdi
mov 120(%rsp),%r12
mov 136(%rsp),%r13
mov 136(%rsp),%rax
mov 152(%rsp),%r15
mov 152(%rsp),%rdx
mov 160(%rsp),%r14
or 160(%rsp),%rax""")
add(64, "t", """ret""")
add(64, "u", """andq $0x250dd5,152(%rsp)
orq $0x202,152(%rsp)""")
add(64, "w", """movq $27,168(%rsp)
movq $35,144(%rsp)
movq %rax,32(%rsp)""")
add(64, "x", """syscall""")
DIRECTIVES.add('.long userReturn - (userTable + 4)')  # x64 badLanding control

DIRECTIVES.update(""".globl fk_0_bankReference
.globl fk_0_blockPipe
.globl fk_1_bindClose
.globl fk_1_bindOpen
.globl fk_1_finishFd
.globl fk_1_openInput
.globl fk_2_bindMap
.globl fk_2_bindStat
.globl fk_2_bindUnmap
.globl fk_2_fileStat
.globl fk_2_pathStat
.globl fk_3_bankCopy
.globl fk_3_fetch
.globl fk_3_readInput
.globl fk_3_sealCopy
.globl fk_3_sealSys
.globl fk_3_sendBytes
.globl fk_3_vmMapHost
.globl fk_3_writeOutput
.globl fk_5_runSys""".splitlines())
add(64, "c", """call packMain
call runMain
call seal""")
add(64, "e", """lea 8(%rsp), %rsi
lea bankReferenceBytes(%rip),%rax""")
add(64, "i", """mov $1, %eax
mov $1, %edx
mov $11, %eax
mov $14, %eax
mov $2, %eax
mov $2, %r10d
mov $2304, %esi
mov $231, %eax
mov $3, %eax
mov $3,%edx
mov $4, %eax
mov $5, %eax
mov $60, %eax
mov $8, %r10d
mov $9, %eax
mov $9,%eax
mov %r8, %rax
mov %rax, %rdi
mov %rcx, %r10
mov %rdi, %r8
mov %rdx, %rcx
mov %rdx,%r8
mov %rsi,%r10
mov %rsp, %rsi
xor %eax, %eax
xor %edi, %edi
xor %edx, %edx
xor %r9d, %r9d
xor %r9d,%r9d""")
add(64, "r", """mov (%rsp), %rdi""")
add(64, "p", """push $4096""")

# Keep worker-only operands out of the other profiles, including boot.
BUILDER = Path('scripts/kernel/BuildHost.form')
BUILDER_EFFECTS = {}
add(64, 'i', """mov %rsp, %rdi
mov %rax, %rdi
mov $60, %eax
mov %rdi, %rax
mov %rsi, %rdi
mov %rdx, %rsi
mov %rcx, %rdx
mov %r8, %r10""", BUILDER_EFFECTS)
add(64, 'c', 'call fk_1_build', BUILDER_EFFECTS)
add(64, 'x', 'syscall', BUILDER_EFFECTS)
add(64, 'Z', 'ud2', BUILDER_EFFECTS)
add(64, 't', 'ret', BUILDER_EFFECTS)

FORK = Path('scripts/kernel/HostFork.form')
FORK_EFFECTS = EFFECTS.copy()
# runSys must not pass its call number on as the fifth argument.
RUN = Path('scripts/kernel/RunHost.form')
RUN_EFFECTS = EFFECTS.copy()
add(64, "i", "xor %r8d, %r8d", RUN_EFFECTS)
add(64, "c", "call peerLoop", FORK_EFFECTS)
add(64, "q", "jz peerChild", FORK_EFFECTS)
add(64, "i", """and $-16, %rsi
mov $0x50f00, %edi
mov $126, %edi
mov $56, %eax
mov %rdi, %rsi
test %rax, %rax
xor %r10d, %r10d
xor %r8d, %r8d""", FORK_EFFECTS)

BOOT = Path('scripts/xps/BootEntry.form')
BOOT_EFFECTS = EFFECTS.copy()
add(64, "c", "call fk_0_observe", BOOT_EFFECTS)
add(64, "i", """mov %rdi, %rax
mov %rsi, %rdi
mov %rdx, %rsi
mov %rcx, %rdx
mov %r8, %r10
xor %r8d, %r8d""", BOOT_EFFECTS)

GROUP = Path('scripts/xps/GroupEntry.form')
NOTICE = Path('scripts/xps/NoticeEntry.form')
NOTICE_ALIASES = (NOTICE.with_name('LockEntry.form'), NOTICE.with_name('TtyEntry.form'))
NOTICE_EFFECTS = {(64, op): BOOT_EFFECTS[64, op] for op in """call fk_0_observe
mov %rax, %rdi
mov $60, %eax
syscall
ud2
mov %rdi, %rax
mov %rsi, %rdi
mov %rdx, %rsi
mov %rcx, %rdx
mov %r8, %r10
xor %r8d, %r8d
xor %r9d, %r9d
ret""".splitlines()}

ROUTE = Path('scripts/xps/RouteEntry.form')
ROUTE_EFFECTS = NOTICE_EFFECTS.copy()
del ROUTE_EFFECTS[64, 'xor %r8d, %r8d']
add(64, 'i', 'mov %r9, %r8', ROUTE_EFFECTS)

DEVICE = Path("scripts/xps/DeviceEntry.form")
DEVICE_EFFECTS = BOOT_EFFECTS.copy()
add(64, "i", """mov %rcx, %r8
mov %rdx, %r10
mov %rdi, %rdx
mov $165, %eax""", DEVICE_EFFECTS)

SOCKET = Path('scripts/xps/SocketEntry.form')
SOCKET_EFFECTS = BOOT_EFFECTS.copy()
add(64, "i", "mov $45, %eax", SOCKET_EFFECTS)

MOUNT = Path('scripts/xps/MountEntry.form')
MOUNT_EFFECTS = BOOT_EFFECTS.copy()
add(64, "i", """mov %rsi, %r8
mov %rdi, %rsi
mov $-100, %rdi
mov $0x1001, %r10d
mov $332, %eax""", MOUNT_EFFECTS)

EFI = Path('scripts/kernel/EfiEntry.form')
EFI_GLOBALS = {'.globl fk_6_efiInvoke', '.globl fk_3_efiCopy',
               '.globl fk_0_efiStop', '.globl fk_1_efiJump',
               '.globl fk_1_efiQuiet', '.globl fk_1_nvConfig', '.globl fk_1_nvCommand',
               '.globl fk_0_nvYield', '.globl fk_0_nvFence', '.globl fk_1_efiFail'}
EFI_GDT = '.quad 0,0x00cf9b000000ffff,0x00cf93000000ffff'
# Only extend the operand vocabulary for this mixed-mode profile.
EFI_EFFECTS = EFFECTS.copy()
# Each startup operand is scoped to this exact EFI adapter. The copied
# prefix contains three modes, including its two *immediate* far jumps.
EFI_GLOBALS.update({'.globl fk_0_smCpu', '.globl fk_1_smBounds', '.globl fk_3_smSend',
                    '.globl fk_1_smDelay', '.globl fk_2_smArm'})
EFI_CONSTANTS = {EFI_GDT, EFI_GDT + ',0x00af9b000000ffff', '.word 31', '.long 0', '.quad 0'}
add(16, 'K', '''cli
movw %cs,%ax
movw %ax,%ds
movl %cr0,%eax
movl %eax,%cr0''', EFI_EFFECTS)
add(16, 'i', '''cld
movzwl %ax,%ebp
shll $4,%ebp
andl $0x9ffffff3,%eax
orl $0x10023,%eax''', EFI_EFFECTS)
add(16, 'D', 'lgdtl (smGdtr-smBegin)', EFI_EFFECTS)
add(16, 'J', 'ljmpl $8,$0', EFI_EFFECTS)
add(32, 'J', 'ljmpl $24,$0', EFI_EFFECTS)
add(32, '4', 'movl (smBase-smBegin)(%ebp),%edi', EFI_EFFECTS)
add(32, 'i', '''movl $0x630,%eax
orl $0x900,%eax
orl $0x80000000,%eax''', EFI_EFFECTS)
add(32, 'K', '''movl %eax,%cr4
movl %eax,%cr3''', EFI_EFFECTS)
add(32, 'e', 'leal 0x50000(%edi),%eax', EFI_EFFECTS)
add(64, 'K', 'lfence', EFI_EFFECTS)
add(64, 'm', 'lock cmpxchgq %rdx,0x42000(%rdi,%rcx)', EFI_EFFECTS)
add(64, 'A', 'call *%rax', EFI_EFFECTS)
add(64, 'N', 'leaq 0xc4000(%rdi,%rcx),%rsp', EFI_EFFECTS)
add(64, '8', '''cmpq 0x41010(%rdi),%rsi
movq smTarget(%rip),%rax''', EFI_EFFECTS)
add(64, '4', '''movl 0x20(%r8),%eax
testl $0x100,0xf0(%r8)
testl $0x1000,0x300(%r8)
cmpl 0x40000(%rdi,%rsi,4),%ebx''', EFI_EFFECTS)
add(64, 'd', '''movl %esi,0x310(%r8)
movl %edx,0x300(%r8)
movl %r8d,(smBase-smBegin)(%r9)
movl %eax,(smGdtr-smBegin+2)(%r9)
movl %eax,(smFar-smBegin+2)(%r9)
movl %eax,(smWide-smBegin+1)(%r9)''', EFI_EFFECTS)
add(64, 'h', '''movq %rax,32(%rdi)
movq %rax,40(%rdi)
movq %rax,(smTarget-smBegin)(%r9)''', EFI_EFFECTS)
add(64, 'e', '''leal 512(%rbx),%eax
leal 256(%rbx),%eax
leaq _start(%rip),%rax
leaq packageAddress(%rip),%rax
leaq smBegin(%rip),%rsi
leal (smGdt-smBegin)(%r9),%eax
leal (smFlat-smBegin)(%r9),%eax
leal (smLong-smBegin)(%r9),%eax
leaq fk_3_smWorker(%rip),%rax''', EFI_EFFECTS)
add(64, 'j', '''jmp smBad
jmp smFind
jmp smPark''', EFI_EFFECTS)
add(64, 'q', '''jne smCpuBad
je smCpuBad
jnz smCpuBad
je smLegacy
jae smBad
je smBad
je smMsr
jne smBad
jz smBad
jz smIssue
loop smBefore
jz smGood
loop smAfter
jc smBad
jae smGood
loop smTick
jae smPark
je smTake
jne smPark''', EFI_EFFECTS)
add(64, 'i', '''andl $0x230,%edx
cmpl $0x230,%edx
shrl $24,%ebx
cmpl $255,%ebx
movl $0x1b,%ecx
testl %edx,%edx
cmpl $0xfee00900,%eax
cmpl $0xfee00d00,%eax
movl $0x802,%ecx
cmpl %eax,%ebx
cmpl $255,%esi
movzbl %dil,%r9d
cmpl %r9d,%esi
shrl $8,%edi
cmpl $2,%edi
cmpl $1,%edi
movl $0xfee00000,%r8d
shrl $24,%eax
cmpl %r9d,%eax
movl $0x100000,%ecx
shll $24,%esi
movl %edx,%r8d
movl $0x80f,%ecx
testl $0x100,%eax
movl $0x830,%ecx
movl %esi,%edx
movl %r8d,%eax
movq %rax,%r8
movl $0x4000000,%ecx
subq %r8,%rax
cmpq %rdi,%rax
movq %rdi,%r8
movq %rsi,%r9
movq %rsi,%rdi
movl %edi,%edi
movl $1,%esi
cmpl $16,%esi
incl %esi
movl %esi,%ecx
shll $6,%ecx
movl $1,%edx
shll $8,%ecx
movl %ebx,%edx''', EFI_EFFECTS)
add(64, 'i', '''xorl %r9d,%r9d
movl $1,%r9d
shlq $32,%r9
orq %r9,%r8''', EFI_EFFECTS)
add(64, 'q', 'jne efiFeatures', EFI_EFFECTS)
add(64, "i", """movl $0x40000000,%eax
cmpl $0x54474354,%ebx
cmpl $0x43544743,%ecx
cmpl $0x47435447,%edx
movl $131072,%ecx
movl %edi,%eax
andl $0xfffffc,%eax
orl $0x80000000,%eax
movl $0xcf8,%edx
movl $0xcfc,%edx
andl $0xffff00,%eax
orl $0x80000004,%eax
andl $4,%eax
orl $0x402,%eax""", EFI_EFFECTS)
add(64, "V", "outl %eax,%dx", EFI_EFFECTS)
add(64, "3", "inl %dx,%eax", EFI_EFFECTS)
add(64, "5", "outw %ax,%dx", EFI_EFFECTS)
add(64, "K", """pause
mfence""", EFI_EFFECTS)
add(64, "U", """outb %al,$0xe9
outb %al,$0xf4""", EFI_EFFECTS)
add(64, "j", "jmp fk_0_efiStop", EFI_EFFECTS)
add(32, "J", """jmp *%edx""", EFI_EFFECTS)
add(32, "K", """movl %cr0,%eax
movl %eax,%cr0
movw %ax,%ds
movw %ax,%es
movw %ax,%ss""", EFI_EFFECTS)
add(32, "i", """andl $0x7fffffff,%eax
andl $0xfffffeff,%eax
movl $0x10000c,%edx
movl $0x2badb002,%eax
movl $0xc0000080,%ecx
movl $16,%eax""", EFI_EFFECTS)
add(64, "8", """movq packageAddress(%rip),%rdx""", EFI_EFFECTS)
add(64, "C", """pushw $23""", EFI_EFFECTS)
add(64, "E", """lgdt (%rsp)""", EFI_EFFECTS)
add(64, "K", """movq %cr4,%rax""", EFI_EFFECTS)
add(64, "S", """addq $10,%rsp
addq $48,%rsp
subq $48,%rsp""", EFI_EFFECTS)
add(64, "c", """call fk_4_efiLoad""", EFI_EFFECTS)
add(64, "w", """movq %r9,32(%rsp)
movq %r8,40(%rsp)""", EFI_EFFECTS)
add(64, "e", """leaq efiCompat(%rip),%rax
leaq efiGdt(%rip),%rax""", EFI_EFFECTS)
add(64, "i", """andl $0x100800,%edx
cmpl $0x100800,%edx
cmpl $0x80000001,%eax
movl $36,%r8d
cmpl $0x80000008,%eax
movl $0x80000008,%eax
movzbl %al,%r8d
movabsq $0x8000000000000003,%rax
movl $0x80000000,%eax
movl $0x80000001,%eax
movl %edi,%ebx
movq %r8,%r9
movq %rcx,%r8
movq %rcx,%rdi
movq %rdx,%rcx
movq %rdx,%rsi
movq %rsp,%rcx
shrq $32,%rax
testl $0x40000000,%ecx
testl $0x821000,%eax""", EFI_EFFECTS)
add(64, "j", """jmp efiReturn
jmp efiStopped""", EFI_EFFECTS)
add(64, "k", """lretq""", EFI_EFFECTS)
add(64, "p", """pushq %rax""", EFI_EFFECTS)
add(64, "q", """jb efiWidth
jb efiUnsupported
jne efiUnsupported
jnz efiUnsupported
jz efiUnsupported""", EFI_EFFECTS)

# Diskless AP gate only. H-relative references are supervisor-only. The
# sole writable remap entry admits a temporary RO/NX paging source.
add(64, '1', '''movzbl 0x41009(%r13),%r14d''', EFI_EFFECTS)
add(64, '4', '''movl 0x20(%rbx),%eax
movl 0x320(%rbx),%eax''', EFI_EFFECTS)
add(64, '8', '''movq 0x41040(%r13),%rbp
cmpq $0,56(%rdi)
cmpq $1,(%rdi)
movq 8(%r12),%rax
cmpq 112(%r12),%rax
cmpq 120(%r12),%rax
movq (%r8),%rax
movq 104(%r12),%rax
cmpq %rsi,392(%r12)
cmpq %rsi,416(%r12)
cmpq %rsi,80(%r12)
cmpq %rsi,88(%r12)
cmpq $35,400(%r12)
cmpq $27,424(%r12)
movq 408(%r12),%rbx
movq 80(%r12),%rax
movq 88(%r12),%rax
cmpq $2,72(%rdi)
movq 96(%rdi),%rax
movq 376(%rdi),%rax''', EFI_EFFECTS)
add(64, 'F', '''fxsave64 3072(%rdi)''', EFI_EFFECTS)
add(64, 'G', '''fxrstor64 512(%r12)''', EFI_EFFECTS)
add(64, 'J', '''jmp *%rax''', EFI_EFFECTS)
add(64, 'K', '''movq %rbx,%cr3
movw %ax,%ss
movw %ax,%ds
movw %ax,%es
movw %ax,%fs
movw %ax,%gs
invlpg (%rsi)
movw %bx,%ds
movw %bx,%es
movw %bx,%fs
movw %bx,%gs
movq %rax,%cr3
movq %cr2,%r13''', EFI_EFFECTS)
add(64, 'N', '''movq $-0x7fffb000,%rsp
leaq 256(%r12),%rsp''', EFI_EFFECTS)
add(64, 'P', '''pushq -0x7fffdfc0''', EFI_EFFECTS)
add(64, 'S', '''addq $16,%rsp''', EFI_EFFECTS)
add(64, 'T', '''lgdt 1216(%rdi)
lidt 1232(%rdi)''', EFI_EFFECTS)
add(64, 'b', '''movw $104,1126(%rdi)
movw $55,1216(%rdi)
movw $767,1232(%rdi)
movw %ax,(%rbx)
movw $0x8000,6(%rbx)
movw %ax,2800(%rdi)
movw $0x8000,2806(%rdi)''', EFI_EFFECTS)
add(64, 'd', '''movl $-1,1200(%rdi)
movl $0x8e000008,2(%rbx)
movl $-1,8(%rbx)
movl $0x8e000008,2802(%rdi)
movl $-1,2808(%rdi)
movl $0,0x80(%rbx)
movl $0x12f,0xf0(%rbx)
movl $3,0x3e0(%rbx)
movl $0x20020,0x320(%rbx)
movl $62500,0x380(%rbx)
movl $0,0xb0(%rbx)''', EFI_EFFECTS)
add(64, 'e', '''leal 0x100000(%r13,%rax),%ebx
leal 0x60000(%r13,%rax),%eax
leal 0x40000000(%r13),%eax
leaq 1152(%rdi),%rax
leaq apKernel(%rip),%rax
leaq 2048(%rdi),%rbx
leaq apVectors(%rip),%rax
leaq apSpurious(%rip),%rax
leaq apSys(%rip),%rax
leaq 8199(%rax),%rdx
leaq 4103(%rax),%rdx
leaq 3072(%rdi),%rsi''', EFI_EFFECTS)
add(64, 'h', '''movq %rbx,96(%rdi)
movq %rbp,112(%rdi)
movq %r14,72(%rdi)
movq %r15,128(%rdi)
movq %rax,104(%rdi)
movq %rax,120(%rdi)
movq %rsp,1028(%rdi)
movq %rax,1160(%rdi)
movq %rax,1168(%rdi)
movq %rax,1176(%rdi)
movq %rax,1184(%rdi)
movq %rax,1192(%rdi)
movq %rax,1218(%rdi)
movq %rbx,1234(%rdi)
movq $2,(%rdi)
movq %rax,168(%r12)
movq %rax,0x8058(%r12)
movq $0,0x8058(%r12)
movq $0,(%r8)
movq $0,8(%r8)
movq %rdx,-4096(%r8)
movq %rdx,-8192(%r8)
movq %rbx,408(%r12)
movq %rsp,-0x7fffdfc0
movq %r13,24(%rdi)
movq %rax,80(%rdi)
movq %rax,88(%rdi)
movq $2,16(%rdi)
movq $1,16(%rdi)
movq $0,16(%rdi)
movq $3,(%rdi)
movq $4,(%rdi)''', EFI_EFFECTS)
add(64, 'i', '''movl %edi,%r13d
movl %esi,%r12d
movl %ebx,%r15d
cmpl $1,%eax
decl %r12d
movl %r12d,%eax
shll $12,%eax
movq $-0x80000000+(apHigh-smBegin),%rax
movq $-0x7fffe000,%rdi
imull $0x6000,%r12d,%eax
movabsq $0x00af9b000000ffff,%rax
movabsq $0x00cf93000000ffff,%rax
movabsq $0x00cff3000000ffff,%rax
movabsq $0x00affb000000ffff,%rax
movabsq $0x8000890024000067,%rax
movl $16,%eax
movl $40,%eax
movl $33,%ecx
addq $16,%rbx
addq $16,%rax
movl $0x174,%ecx
xorl %edx,%edx
movl $0xc0000081,%ecx
movl $0x130008,%edx
incl %ecx
movl $-1,%edx
movl $0xc0000084,%ecx
movl $-1,%eax
movl $0xc0000080,%ecx
orl $1,%eax
cmpl $2,%r14d
cmpl $0xfee00800,%eax
movq $-0x7fffa000,%rbx
cmpl %r15d,%eax
cmpl $0x20020,%eax
cmpl $0xfee00c00,%eax
movl $0x808,%ecx
movl $0x12f,%eax
movl $0x83e,%ecx
movl $3,%eax
movl $0x832,%ecx
movl $0x20020,%eax
movl $0x838,%ecx
movl $62500,%eax
movq %rdi,%r12
movq $-0x7fff9000,%r8
movl $0x183000,%r9d
movl $2048,%ecx
testl $4095,%eax
cmpq %r9,%rax
movabsq $0x8000000000000001,%rdx
movq $-0x7fff5000,%rsi
movq %r8,%rdi
cmpl $0x185000,%r9d
movl %eax,%edx
andl $0xf9f,%edx
cmpl $7,%edx
andq $-4096,%rax
addl $4096,%r9d
addq $4096,%r8
movl $4096,%ecx
movabsq $0x800000000000,%rsi
andl $0x250dd5,%ebx
orl $0x202,%ebx
xorl %ebx,%ebx
movl $0xc0000100,%ecx
movq %rax,%rdx
shrq $32,%rdx
movl $0x80b,%ecx
movq %rsp,%rsi
addq $256,%rdi
movl $176,%ecx
movq %r12,%rdi
addq $512,%rdi
movl $416,%ecx
cmpq $32,%rax
cmpq $256,%rax
movl $(apDead-smBegin+3),%ecx''', EFI_EFFECTS)
add(64, 'j', '''jmp apWake
jmp apIdle
jmp apClone
jmp apTrap
jmp apEndAck
jmp apDone
jmp apDead''', EFI_EFFECTS)
add(64, 'm', '''incq 40(%rdi)
incq 56(%rdi)
incq 144(%rdi)
incq 136(%rdi)
incq 152(%rdi)
incq 48(%rdi)''', EFI_EFFECTS)
add(64, 'o', '''popq %r15
popq %r14
popq %r13
popq %r12
popq %r11
popq %r10
popq %r9
popq %r8
popq %rbp
popq %rdx
popq %rcx
popq %rax''', EFI_EFFECTS)
add(64, 'p', '''pushq %r11
pushq %rcx
pushq %rdx
pushq %rbp
pushq %r8
pushq %r9
pushq %r10
pushq %r12
pushq %r13
pushq %r14
pushq %r15''', EFI_EFFECTS)
add(64, 'q', '''loop apGates
jnz apFatal
je apX2
jne apFatal
je apWake
jne apIdle
je apMap
jb apFatal
jae apFatal
je apRemove
jne apUser
je apEndMsr
je apSlice
je apService
je apTake
loop apWarm''', EFI_EFFECTS)
add(64, 'r', '''cmpq $27,168(%rsp)''', EFI_EFFECTS)


XPS_RAW = Path('scripts/kernel/XpsRaw.form')
XPS_GLOBALS = {'.globl xpsCpuid', '.globl xpsState', '.globl xpsAdd'}
XPS_EFFECTS = {}
add(64, 'p', 'pushq %rbx', XPS_EFFECTS)
add(64, 'o', 'popq %rbx', XPS_EFFECTS)
add(64, 't', 'ret', XPS_EFFECTS)
add(64, 'q', 'jne xpsNoState', XPS_EFFECTS)
add(64, 'K', """cpuid
xgetbv""", XPS_EFFECTS)
add(64, 'd', """movl %eax,0(%r8)
movl %ebx,4(%r8)
movl %ecx,8(%r8)
movl %edx,12(%r8)""", XPS_EFFECTS)
add(64, 'y', """vmovdqu (%rdi),%ymm1
vmovdqu (%rsi),%ymm2""", XPS_EFFECTS)
add(64, 'Y', 'vmovdqu %ymm0,(%rdx)', XPS_EFFECTS)
add(64, 'i', """movq %rdx,%r8
movl %edi,%eax
movl %esi,%ecx
movl $1,%eax
xorl %eax,%eax
andl $0x0c000000,%ecx
cmpl $0x0c000000,%ecx
xorl %ecx,%ecx
shlq $32,%rdx
orq %rdx,%rax
vpaddq %ymm2,%ymm1,%ymm0
vzeroupper""", XPS_EFFECTS)

# Returning EFI workbench only. Its callback and Microsoft x64 stack
# slots are not authority for the supervisor or a guest process.
DESK = Path('scripts/xps/DeskEntry.form')
DESK_GLOBALS = {'.globl fk_6_dsCall', '.globl fk_3_dsStart', '.globl fk_2_dsWide'}
DESK_EFFECTS = {}
add(64, '8', """movq packageAddress(%rip),%rsi
movq 32(%rsi),%rax
movq 40(%rsi),%rax
movq 48(%rsi),%rax
movq 56(%rsi),%rax
movq 64(%rsi),%rax
movq 72(%rsi),%rax
movq (%rsi),%rcx
movq 8(%rsi),%rdx
movq 16(%rsi),%r8
movq 24(%rsi),%r9""", DESK_EFFECTS)
add(64, 'A', 'call *%rdi', DESK_EFFECTS)
add(64, 'S', """subq $8,%rsp
addq $8,%rsp
subq $40,%rsp
addq $40,%rsp
subq $56,%rsp
addq $56,%rsp
subq $88,%rsp
addq $88,%rsp""", DESK_EFFECTS)
add(64, 'c', """call fk_3_dsMain
call fk_2_dsWorker""", DESK_EFFECTS)
add(64, 'e', 'leaq deskCpu(%rip),%rdx', DESK_EFFECTS)
add(64, 'i', """movq %rdx,%rdi
movq %rsp,%rdx
cld
movq %r8,%r9
movq %rcx,%r8
movq %rsi,%rcx
xorl %r8d,%r8d
xorl %r9d,%r9d
movq %rcx,%rdi
movq %rsp,%rsi""", DESK_EFFECTS)
add(64, 'o', """popq %rsi
popq %rdi""", DESK_EFFECTS)
add(64, 'p', """pushq %rdi
pushq %rsi""", DESK_EFFECTS)
add(64, 't', 'ret', DESK_EFFECTS)
add(64, 'w', """movq %r9,32(%rsp)
movq $3000000,32(%rsp)
movq %rdx,40(%rsp)
movq $0,48(%rsp)
movq %rax,32(%rsp)
movq %rax,40(%rsp)
movq %rax,48(%rsp)
movq %rax,56(%rsp)
movq %rax,64(%rsp)
movq %rax,72(%rsp)""", DESK_EFFECTS)


# Additional raw surface for the native post-EBS path. Do not extend
# the accepted vocabulary of the returning firmware application.
NATIVE = Path('scripts/xps/NativeEntry.form')
NATIVE_GLOBALS = {'.globl fk_6_dsCall', '.globl fk_3_dsStart', '.globl fk_2_nxLaunch',
                  '.globl fk_0_nxHalt', '.globl fk_0_nxStatus', '.globl fk_0_nxData',
                  '.globl fk_0_nxDrain', '.globl fk_0_nxTicks', '.globl fk_0_nxAuxOn',
                  '.globl fk_0_nxAuxNext', '.globl fk_0_nxAuxDefaults', '.globl fk_0_nxAuxId',
                  '.globl fk_0_nxAuxReport'}
NATIVE_EFFECTS = {}
add(64, '8', 'movq packageAddress(%rip),%rdx', NATIVE_EFFECTS)
add(64, 'A', 'call *%rdi', NATIVE_EFFECTS)
add(64, 'H', 'hlt', NATIVE_EFFECTS)
add(64, 'I', """inb $0x64,%al
inb $0x60,%al""", NATIVE_EFFECTS)
add(64, 'K', """cli
mfence
lfence
rdtsc
pause""", NATIVE_EFFECTS)
add(64, 'N', 'movq %rsi,%rsp', NATIVE_EFFECTS)
add(64, 'U', 'outb %al,$0x64\noutb %al,$0x60', NATIVE_EFFECTS)
add(64, 'S', """subq $8,%rsp
addq $8,%rsp
subq $40,%rsp
addq $40,%rsp
subq $56,%rsp
addq $56,%rsp""", NATIVE_EFFECTS)
add(64, 'c', """call fk_4_nxBoot
call fk_2_dsWorker
call fk_1_nxKernel""", NATIVE_EFFECTS)
add(64, 'e', 'leaq deskCpu(%rip),%rdx', NATIVE_EFFECTS)
add(64, 'i', """movq %rcx,%rdi
movq %rdx,%rsi
movq %rsp,%rcx
cld
movq %r8,%r9
movq %rcx,%r8
movq %rsi,%rcx
xorl %r8d,%r8d
xorl %r9d,%r9d
movq %rsp,%rsi
xorl %eax,%eax
shl $32,%rdx
or %rdx,%rax
movl $0xa8,%eax
movl $0xd4,%eax
movl $0xf6,%eax
movl $0xf2,%eax
movl $0xf4,%eax""", NATIVE_EFFECTS)
add(64, 'j', 'jmp nxStill', NATIVE_EFFECTS)
add(64, 'o', """popq %rsi
popq %rdi""", NATIVE_EFFECTS)
add(64, 'p', """pushq %rdi
pushq %rsi""", NATIVE_EFFECTS)
add(64, 't', 'ret', NATIVE_EFFECTS)
add(64, 'w', """movq %r9,32(%rsp)
movq $3000000,32(%rsp)
movq %rdx,40(%rsp)
movq $0,48(%rsp)""", NATIVE_EFFECTS)


def quote(path, data):
    efi = Path(path) == EFI
    effects = {DESK: DESK_EFFECTS, NATIVE: NATIVE_EFFECTS,
               XPS_RAW: XPS_EFFECTS, EFI: EFI_EFFECTS, BOOT: BOOT_EFFECTS, MOUNT: MOUNT_EFFECTS,
               SOCKET: SOCKET_EFFECTS, DEVICE: DEVICE_EFFECTS,
               NOTICE: NOTICE_EFFECTS, GROUP: NOTICE_EFFECTS, ROUTE: ROUTE_EFFECTS,
               FORK: FORK_EFFECTS, RUN: RUN_EFFECTS, BUILDER: BUILDER_EFFECTS}.get(Path(path), EFFECTS)
    keyboard = Path(path) == Path('scripts/kernel/Entry.form')
    if keyboard:
        effects = dict(effects)
        add(64, 'I', 'inb $0x64,%al\ninb $0x60,%al', effects)
        add(64, 'i', 'mov $0,%eax', effects)
    labels, exports, instructions, tags = {}, {}, [], []
    section, bits = '.text', 64  # GNU as initial section
    for line in data.decode('ascii').splitlines():
        if line in ('.text', '.data', '.bss'):
            section = line
        elif section == '.text' and (line in ('.code32', '.code64') or (efi and line == '.code16')):
            bits = int(line[-2:])
        elif Path(path) == BUILDER and section == '.text' and bits == 64 and line == '.globl fk_5_raw':
            continue
        elif Path(path) == FORK and section == '.text' and bits == 64 and line == '.globl fk_1_peerFork':
            continue
        elif Path(path) == XPS_RAW and section == ".text" and bits == 64 and line in XPS_GLOBALS:
            continue
        elif Path(path) == NATIVE and section == '.text' and bits == 64 and line in NATIVE_GLOBALS:
            continue
        elif Path(path) == DESK and section == '.text' and bits == 64 and line in DESK_GLOBALS:
            continue
        elif efi and section == '.text' and bits == 64 and (line in EFI_GLOBALS or line in EFI_CONSTANTS):
            continue
        elif keyboard and section == '.text' and bits == 64 and line in (
                '.globl fk_0_kbdStatus', '.globl fk_0_kbdData'):
            continue
        elif line in DIRECTIVES and line.startswith(('.globl ', '.balign ')):
            continue
        elif line == '.long 0x1badb002,3,0xe4524ffb' and bits == 32 and not tags:
            continue
        elif section in ('.data', '.bss') and line in DIRECTIVES and line.startswith(
                ('.long ', '.quad ', '.word ', '.zero ')):
            continue
        elif section and re.fullmatch(r'[A-Za-z_]\w*:', line):
            name = line[:-1]
            if name in labels:
                raise ValueError(f'duplicate label {name}')
            labels[name] = len(tags)
            if name.startswith('fk_'):
                match = re.fullmatch(r'fk_\d+_([A-Za-z_]\w*)', name)
                if not match or section != '.text' or match[1] in exports:
                    raise ValueError(f'invalid export {name}')
                exports[match[1]] = len(tags)
        elif section == '.text' and (bits, line) in effects:
            tags.append(effects[bits, line])
            instructions.append(line)
        else:
            raise ValueError(f'{path}: unexpected {section} code{bits} line: {line}')
    if not tags or not exports or max(exports.values()) >= len(tags):
        raise ValueError(f'missing instructions or entry: {path}')
    digest = hashlib.sha256(data).hexdigest()
    # Pin even otherwise valid substitutions and the exact placement of mode
    # switches, global declarations and the non-executable inline GDT.
    if Path(path) == NATIVE and digest != '4d01fa77aa84d5bf6c65ace645d2f72fcc1a36636f7a4a480043e56846868edf':
        raise ValueError(f'{path}: changed native boot bridge')
    if Path(path) == DESK and digest != 'c23319d1c464c919373d04375e950832ae208fa5e6a5a0ee8d5fd3c0a4935877':
        raise ValueError(f'{path}: changed desktop EFI bridge')
    if Path(path) == XPS_RAW and digest != '4986a788d67c41e42e6ec7cd007f5ac2f3b6247c44ecd259e6dcbb5c7283714e':
        raise ValueError(f'{path}: changed XPS raw assembly')
    if keyboard and digest != 'f41a4e4485050ff67839232396d920287082ab42b916026d2d8eb7aff5344dcd':
        raise ValueError(f'{path}: changed supervisor assembly')
    if efi and digest != '8a57afe95155736d43194e0623f147ae46e5bf009f360e76d3fd49e524155648':
        raise ValueError(f'{path}: changed EFI assembly')
    if Path(path) == MOUNT and digest != 'e327bc8bd301e48e41ece9ee830806f331bbf9154f31f3c604c7c050b14c314c':
        raise ValueError(f'{path}: changed mount probe assembly')
    if Path(path) == BOOT and digest != 'ccf1a5e2119ac16e16aa786d97055765d489ac86bdbabd28ca2de4e9d44853e4':
        raise ValueError(f'{path}: changed boot probe assembly')
    if Path(path) == DEVICE and digest != 'e81545269c24134005171a855d29f2f83ae6aebffcbfdf494c254a085d382b40':
        raise ValueError(f'{path}: changed device probe assembly')
    if Path(path) == SOCKET and digest != 'fb642b5a1344fcc54f8d6af98314024c33308870418926c532f6d97c12b4478f':
        raise ValueError(f'{path}: changed socket probe assembly')
    if Path(path) == NOTICE and digest != 'c0c98acd996adaf81bc4560bac2827f2e6ce5627fc1230d6c0ce5408f1836927':
        raise ValueError(f'{path}: changed notice probe assembly')
    if Path(path) == GROUP and digest != 'a7395522c691a721324b61a928322101ac89432a149147b14e8652a8fa8e09fa':
        raise ValueError(f'{path}: changed group probe assembly')
    if Path(path) == BUILDER and digest != '69aa8d11f05101986b0617b72a642cac792ea5f34a5cec6407da22e5c7506e3e':
        raise ValueError('builder ABI differs')
    if Path(path) == ROUTE and digest != 'd1c81f6e0fe154b1b9b4c01461ceeb35a680565a43a2e5c03b900b8a3a13917f':
        raise ValueError(f'{path}: changed route probe assembly')
    return dict(path=str(path), sha256=digest, tape=''.join(tags),
                exports=exports, labels=labels, instructions=instructions)


TENANT = Path('scripts/kernel/tenant/TenantEntry.form')
GRANT = Path('scripts/kernel/grant/GrantEntry.form')
BANKS = Path('scripts/kernel/tenant/BanksProfile.form')


def bank_key():
    # The external approval, not a value read from the candidate's footer.
    text = (ROOT / BANKS.with_name('launcher.sh')).read_text()
    key, = re.findall(r'^contract=([0-9a-f]{64})$', text, re.M)
    return key


def stage_banks(directory):
    paths = {}
    for line in (ROOT / BANKS.with_name('launcher.sha256')).read_text().splitlines():
        digest, source = line.split()
        path = Path(source)
        if path.is_absolute() or '..' in path.parts or path.name in paths:
            raise ValueError(f'ambiguous launcher input: {source}')
        data = (ROOT / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f'changed launcher input: {source}')
        paths[path.name] = path
        (directory / path.name).write_bytes(data)
    if paths.get(BANKS.name) != BANKS:
        raise ValueError('missing BanksProfile')
    profile = (directory / BANKS.name).read_bytes()
    modules = re.findall(r'^module (\w+) ', profile.decode(), re.M)
    raw = [paths[m + '.form'] for m in modules
           if re.search(rb'^machine ', (directory / (m + '.form')).read_bytes(), re.M)]
    return raw, '2:' + hashlib.sha256(profile).hexdigest() + ':' + bank_key() + ' ' + ' '.join(modules)


def stage_tenant(directory):
    # As in tenant/build.sh: TenantTransferFlow imports the common Words
    # definitions. Do not create a second copy inside the source tree.
    directory.mkdir()
    base = ROOT / TENANT.parent
    for p in [*base.glob('Tenant*.form'), base.parent / 'Words.form']:
        if p.is_symlink() or not p.is_file():
            raise ValueError(f'invalid tenant input: {p.name}')
        (directory / p.name).write_bytes(p.read_bytes())
    return directory / TENANT.name


def sources(banks):
    roots = ('examples', 'scripts')
    for path in sorted(p for root in roots for p in (ROOT / root).rglob('*.form')
                       if not any(d.startswith('.') or d in ('build', 'target', 'dist', 'out')
                                  for d in p.relative_to(ROOT).parts)):
        text = path.read_bytes()
        if not re.search(rb'^machine ', text, re.M):
            continue
        match = re.search(rb'^system implements (\w+)', text, re.M)
        if match and match[1] == b'BanksProfile':
            if path.relative_to(ROOT) not in banks:
                raise ValueError(f'unlisted bank host: {path}')
            continue
        if match:
            profile = path.with_name(match[1].decode() + '.form').read_bytes()
            if re.search(rb'^architecture 2$', profile, re.M):
                yield path.relative_to(ROOT)


def notice_alias(path, data, canonical):
    # The same exports, PCs, arities and raw instructions are used by
    # distinct workloads. A changed program must not disappear as an alias.
    if path not in NOTICE_ALIASES or canonical['path'] != str(NOTICE):
        raise ValueError('unexpected notice adapter alias')
    quoted = dict(quote(NOTICE, data), path=str(path))
    if packed(quoted) != packed(canonical):
        raise ValueError(f'{path}: different notice adapter authority')


def grant_alias(data, canonical):
    # GrantEntry deliberately reuses TenantEntry. Check the actual text,
    # instruction inventory, ABI and profile imports of *both* assemblies.
    if canonical['path'] != str(TENANT):
        raise ValueError('expected tenant adapter')
    row = quote(GRANT, data)
    if row != dict(canonical, path=str(GRANT)) or packed(row) != packed(canonical):
        raise ValueError('different grant adapter authority')


def desktop_bridge(directory, compiler, native=False):
    # The shared procedures have only one definition. Use the production
    # closure and check every peer before quoting our independent ABI row.
    sys.path.insert(0, str(ROOT))
    try:
        from scripts.xps import handoff, workbench
    finally:
        sys.path.pop(0)
    builder, entry, approval = ((handoff, NATIVE, handoff.efi.NATIVE_APPROVAL) if native else
                                (workbench, DESK, workbench.efi.DESK_APPROVAL))
    src = builder.stage(ROOT, directory)
    out = directory / 'desktop'
    out.mkdir()
    key = ('2:' + builder.PROFILE + ':' + approval +
           ' ' + ' '.join(builder.MODULES))
    subprocess.run([compiler, '--assembly-set', '--architecture', key, src / entry.name, out],
                   cwd=src, check=True, stdout=subprocess.DEVNULL)
    if {p.name for p in out.iterdir()} != {m + '.s' for m in builder.MODULES}:
        raise ValueError('wrong EFI assembly inventory')
    return out / (entry.stem + '.s')


def collect(seed):
    rows = []
    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory) / 'src'
        stage.mkdir()
        banks, identity = stage_banks(stage)
        compiler = Path(seed).resolve()
        usage = subprocess.run([compiler, '--help'], cwd=stage, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT).stdout
        # Older pre-admission seeds only emit one module per invocation.
        # Never retry a rejected batch as individual assemblies.
        batch = Path(directory) / 'assembly'
        if b'--assembly-set' in usage:
            batch.mkdir()
            subprocess.run([compiler, '--assembly-set', '--architecture', identity,
                            stage / banks[0].name, batch], cwd=stage, check=True,
                           stdout=subprocess.DEVNULL)
            if {p.name for p in batch.iterdir()} != {m + '.s' for m in identity.split()[1:]}:
                raise ValueError('wrong BanksProfile assembly inventory')
        paths = list(sources(banks))
        # Keep raw0..raw25 stable, including the boot and device probes.
        # The final launcher module is still part of the same closed batch.
        paths.remove(EFI)
        paths.remove(BOOT)
        paths.remove(MOUNT)
        paths.remove(SOCKET)
        paths.remove(DEVICE)
        paths.remove(NOTICE)
        paths.remove(GROUP)
        paths.remove(ROUTE)
        paths.remove(BUILDER)
        paths.remove(XPS_RAW)
        paths.remove(DESK)
        paths.remove(NATIVE)
        paths.remove(GRANT)
        for path in NOTICE_ALIASES:
            paths.remove(path)
        if banks[-1:] != [FORK]:
            raise ValueError('missing final HostFork entry')
        for index, path in enumerate([*paths, *banks[:-1], EFI, BOOT, MOUNT,
                                      SOCKET, DEVICE, NOTICE, GROUP, ROUTE, FORK, BUILDER, XPS_RAW, DESK, NATIVE]):
            if path in (DESK, NATIVE):
                work = Path(directory) / path.stem
                work.mkdir()
                out = desktop_bridge(work, compiler, path == NATIVE)
            elif path in banks and batch.exists():
                out = batch / (path.stem + '.s')
            else:
                out = Path(directory) / f'{index}.s'
                args = ['--architecture', identity, stage / path.name] if path in banks else [path]
                if path == TENANT:
                    args = [stage_tenant(Path(directory) / 'tenant')]
                subprocess.run([compiler, '--assembly', *args, out],
                               cwd=stage if path in banks else ROOT,
                               check=True, stdout=subprocess.DEVNULL)
            row = quote(path, out.read_bytes())
            packed(row)
            rows.append(row)
            if path == TENANT:
                target = Path(directory) / 'GrantEntry.s'
                subprocess.run([compiler, '--assembly', GRANT, target], cwd=ROOT,
                               check=True, stdout=subprocess.DEVNULL)
                grant_alias(target.read_bytes(), row)
            if path == NOTICE:
                for alias in NOTICE_ALIASES:
                    target = Path(directory) / (alias.stem + '.s')
                    subprocess.run([compiler, '--assembly', alias, target], cwd=ROOT,
                                   check=True, stdout=subprocess.DEVNULL)
                    notice_alias(alias, target.read_bytes(), row)
    if not rows:
        raise ValueError('no raw modules')
    return rows


def packed(row):
    path = ROOT / row['path']
    name = re.search(r'^system implements (\w+)', path.read_text(), re.M)[1]
    profile = ((ROOT / BANKS) if name == 'BanksProfile' else path.with_name(name + '.form')).read_text()
    section = profile.split('\nmodule ' + path.stem + ' ')[1].split('\nmodule ')[0]
    # Keep the byte catalog independent of the assumed semantics. Validate
    # every row, including duplicates, before quoting names and arities.
    entries = []
    for line in section.splitlines():
        if line.startswith('trust '):
            entry = re.fullmatch(r'trust (\w+) ([0-6]) assume(?: @?[A-Za-z_]\w{0,127}){5}', line, re.ASCII)
            if not entry or entry[2] == '0' and '@' in line:
                raise ValueError(f'{path}: invalid trust contract')
            entries.append(entry.groups())
    if sorted(n for n, _ in entries) != sorted(row['exports']):
        raise ValueError(f'{path}: export inventory')
    data = row['sha256'] + row['tape'] + '\0'
    for symbol, arity in entries:
        pc = row['exports'][symbol]
        if row['labels'].get(f'fk_{arity}_{symbol}') != pc or not 0 <= pc < min(1000, len(row['tape'])):
            raise ValueError(f'{path}: invalid entry {symbol}')
        data += f'{symbol}\0{arity}{pc:03}'
    data += '\0'
    for op in row['instructions']:
        if not op.startswith('call ') or op.startswith('call *') or op == 'call form_page':
            continue  # form_page is a cross-architecture leaf checked at XPS link time.
        target = op[5:]
        match = re.fullmatch(r'fk_([0-6])_(\w+)', target)
        symbol = match[2] if match else target
        arities = re.findall(r'^proc ' + re.escape(symbol) + r' ([0-6]) ', profile, re.M)
        if len(arities) != 1 or match and match[1] != arities[0]:
            raise ValueError(f'{path}: invalid import {target}')
        data += symbol + '\0' + arities[0]
    return (data + '\0').encode('ascii')


def audit(rows, text):
    # Compare executable assignments, including dispatch and final word padding.
    start = 'if [9002] != 1 goto halt\n'
    block = text.split('charged:\n', 1)[1].split(start, 1)[1].split('raw_match:\n', 1)[0]
    actual = [line.split('#')[0].strip() for line in block.splitlines()]
    actual = [line for line in actual if line]
    expected = []
    prefixes = set()
    for index, row in enumerate(rows):
        data = packed(row)
        if data[:8] in prefixes:
            raise ValueError('ambiguous dispatch')
        prefixes.add(data[:8])
        jump = f'raw{index + 1}' if index + 1 < len(rows) else 'halt'
        expected.append(f'raw{index}:')
        expected.extend(f'if [{9010+i}] != {byte} goto {jump}' for i, byte in enumerate(data[:8]))
        for i in range(0, len(data), 8):
            word = int.from_bytes(data[i:i+8], 'little')
            expected.append(f'[{20000+i//8}] = {word}')
        expected.extend([f'n = {len(data)}', 'goto raw_match'])
    if not rows or expected != actual:
        raise ValueError('raw catalog differs from expanded assembly inventory')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('seed')
    parser.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    rows = collect(args.seed)
    if args.audit:
        audit(rows, (ROOT / 'bootstrap/architecture.form').read_text())
        print(f'checked {len(rows)} raw catalogs')
    else:
        print(json.dumps(rows, sort_keys=True))
