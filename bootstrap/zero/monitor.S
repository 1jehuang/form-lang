# GNU as --64, no relocations. Linux ELF with RX image and zero-filled RW RAM.
.intel_syntax noprefix
.set image, 0x400000
.set path,  0x1000000
.set bytes, 0x1001000
.set textbuf, 0x2000000
.set bytes_limit,textbuf-bytes-1
.set codebuf, 0x4000000
.set host,  0x10000000
.set guest, 0x18000000
.set top,   0x20000000
.set arg, host+9995*8
base:
.ascii "\177ELF\2\1\1"
.zero 9
.short 2,62
.long 1
.quad image+(start-base),64,0
.long 0
.short 64,56,2,0,0,0
.long 1,5
.quad 0,image,0,end-base,end-base,4096
.long 1,6
.quad 0,path,0,0,top-path,4096
seed: .asciz "bootstrap/registers-seed.form"
birth: .asciz "bootstrap/zero/birth.form"
start:
    lea rdi,[rip+seed]
    mov esi,textbuf
    mov edx,131072
    call file
    mov esi,textbuf
    call parse
    push rcx
    lea rdi,[rip+birth]
    mov esi,guest+524288*8
    mov edx,131072
    call file
    pop rcx
    mov esi,codebuf
    call child
    cmp qword ptr [guest+524285*8],0
    jne fail
    mov rcx,[guest+524287*8]
    cmp rcx,16777216-1048576
    ja fail
    mov esi,guest+1048576*8
    call parse
    call clear
    mov esi,codebuf
    mov r12d,host
    call run
fail:
    mov edi,1
exit:
    mov eax,60
    syscall

# Read a regular file (rdi) to cells (rsi), maximum rdx bytes.
# Read one extra to detect truncation. Return length in rcx.
file:
    cmp rdx,bytes_limit
    ja fail
    lea rax,[rsi+rdx*8]
    cmp rax,top
    jae fail
    push rsi
    lea r8,[rdx+1]
    xor esi,esi
    mov eax,2                     # open read-only
    syscall
    xchg rdi,rax
    mov esi,bytes
more:
    mov rdx,r8
    xor eax,eax                   # read
    syscall
    test rax,rax
    js fail
    jz eof
    add rsi,rax
    sub r8,rax
    jz fail
    jmp more
eof:
    mov eax,3                     # close
    syscall
    sub esi,bytes
    mov ecx,esi
    push rcx
    mov esi,bytes
    mov rdi,[rsp+8]
copy:
    jrcxz copied
    lodsb
    test al,al
    jle fail
    movzx eax,al
    stosq
    dec ecx
    jmp copy
copied:
    xor eax,eax
    stosq
    pop rcx
    pop rdi
    ret

# Canonical A count followed by 4*count decimal fields, one space or LF
# before each number, no trailing separator. rsi cells, rcx length.
parse:
    lea rbp,[rsi+rcx*8]
    lodsq
    cmp rax,65
    jne fail
    call number
    cmp rax,(host-codebuf)/32
    ja fail
    lea rcx,[rax*4]
    mov edi,codebuf
    xor ebx,ebx
fields:
    cmp rbx,rcx
    je parsed
    call number
    stosq
    inc ebx
    jmp fields
parsed:
    cmp rsi,rbp
    jne fail
    ret
number:
    lodsq
    cmp rax,32
    je digit
    cmp rax,10
    jne fail
digit:
    xor eax,eax
again:
    cmp rsi,rbp
    jae fail
    mov rdx,[rsi]
    sub rdx,48
    cmp rdx,9
    ja fail
    imul rax,rax,10
    add rax,rdx
    add rsi,8
    cmp rsi,rbp
    je done
    cmp qword ptr [rsi],32
    ja again
done:
    ret

clear:
    push rcx
    mov edi,guest
    mov ecx,16777216
    xor eax,eax
    rep stosq
    pop rcx
    ret

# rsi program, rcx word count. r12 memory, r13 bound, r14 code,
# r15 instruction count, rbp instruction index, rsp register bank.
child:
    mov r12d,guest
run:
    mov r13d,top
    sub r13,r12
    shr r13,3
    mov r14,rsi
    test cl,3
    jnz fail
    shr rcx,2
    mov r15,rcx
    xor ebp,ebp
    sub rsp,27*8
    mov rdi,rsp
    mov ecx,27
    xor eax,eax
    rep stosq
    jmp fetch
advance:
    inc rbp
fetch:
    cmp rbp,r15
    ja fail
    je halt
    mov rsi,rbp
    shl rsi,5
    add rsi,r14
    lodsq
    mov rbx,[rsi]
    mov rcx,[rsi+8]
    mov rdx,[rsi+16]
    cmp rax,7
    je jump
    cmp rbx,26
    ja fail
    cmp rax,6
    je branch
    test rax,rax
    jz put
    cmp rcx,26
    ja fail
    mov rcx,[rsp+rcx*8]
    cmp rax,4
    je store
    cmp rax,3
    je load
    cmp rdx,26
    ja fail
    mov rdx,[rsp+rdx*8]
    cmp rax,2
    je minus
    cmp rax,1
    jne fail
    add rcx,rdx
    jc fail
    jmp put
minus:
    sub rcx,rdx
    jnc put
    xor ecx,ecx
    jmp put
load:
    cmp rcx,r13
    jae fail
    mov rcx,[r12+rcx*8]
put:
    mov [rsp+rbx*8],rcx
    jmp advance
halt:
    add rsp,27*8
    ret
branch:
    cmp qword ptr [rsp+rbx*8],0
    jne advance
    mov rbx,rcx
    mov rcx,rdx
jump:
    test rbx,rbx
    jnz back
    add rbp,rcx
    jc fail
    jmp fetch
back:
    cmp rbx,1
    jne fail
    sub rbp,rcx
    jmp fetch
store:
    mov rbx,[rsp+rbx*8]
    cmp rbx,r13
    jae fail
    mov [r12+rbx*8],rcx
    cmp rbx,9999
    jne advance
    cmp r12d,host
    jne advance
    cmp rcx,1
    jne params
    call clear
    jmp advance
params:
    mov rsi,[arg]
    mov rdx,[arg+8]
    cmp rsi,r13
    jae fail
    lea rsi,[r12+rsi*8]
    cmp rcx,2
    je input
    mov eax,top
    sub rax,rsi
    shr rax,3
    cmp rdx,rax
    ja fail
    cmp rcx,4
    je output
    cmp rcx,3
    jne fail
    push r12
    push r13
    push r14
    push r15
    push rbp
    mov rcx,rdx
    call child
    pop rbp
    pop r15
    pop r14
    pop r13
    pop r12
    jmp advance
input:
    mov edi,path
name:
    cmp edi,path+4096
    jae fail
    cmp esi,top
    jae fail
    lodsq
    cmp rax,127
    ja fail
    stosb
    test al,al
    jnz name
    cmp rdx,r13
    jae fail
    lea rsi,[r12+rdx*8]
    mov edi,path
    mov rdx,[arg+16]
    call file
    mov [arg+24],rcx
    jmp advance
output:
    shl rdx,3
write:
    xor edi,edi
    test rdx,rdx
    jz exit
    inc edi
    mov eax,1                     # write stdout
    syscall
    test rax,rax
    jle fail
    add rsi,rax
    sub rdx,rax
    jmp write
end:
