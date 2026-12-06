.text
.p2align 5
.globl form_aligned_sum
.type form_aligned_sum, @function
form_aligned_sum:
test dil, 31
jz form_aligned_dispatch_fixed
test dil, 16
jnz form_aligned_dispatch_hi
form_aligned_peel3:
mov rcx, qword ptr [rdi + 0]
add rcx, qword ptr [rdi + 8]
add rcx, qword ptr [rdi + 16]
add rcx, qword ptr [rdi + 4088]
add rdi, 24
form_aligned_vectors:
vmovdqa ymm0, ymmword ptr [rdi + 0]
vmovdqa ymm1, ymmword ptr [rdi + 32]
vmovdqa ymm2, ymmword ptr [rdi + 64]
vmovdqa ymm3, ymmword ptr [rdi + 96]
vmovdqa ymm4, ymmword ptr [rdi + 128]
vmovdqa ymm5, ymmword ptr [rdi + 160]
vmovdqa ymm6, ymmword ptr [rdi + 192]
vmovdqa ymm7, ymmword ptr [rdi + 224]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 256]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 288]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 320]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 352]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 384]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 416]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 448]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 480]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 512]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 544]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 576]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 608]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 640]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 672]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 704]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 736]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 768]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 800]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 832]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 864]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 896]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 928]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 960]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 992]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 1024]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 1056]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 1088]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 1120]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 1152]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 1184]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 1216]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 1248]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 1280]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 1312]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 1344]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 1376]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 1408]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 1440]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 1472]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 1504]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 1536]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 1568]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 1600]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 1632]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 1664]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 1696]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 1728]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 1760]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 1792]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 1824]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 1856]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 1888]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 1920]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 1952]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 1984]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 2016]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 2048]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 2080]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 2112]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 2144]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 2176]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 2208]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 2240]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 2272]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 2304]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 2336]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 2368]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 2400]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 2432]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 2464]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 2496]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 2528]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 2560]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 2592]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 2624]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 2656]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 2688]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 2720]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 2752]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 2784]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 2816]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 2848]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 2880]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 2912]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 2944]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 2976]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 3008]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 3040]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 3072]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 3104]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 3136]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 3168]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 3200]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 3232]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 3264]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 3296]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 3328]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 3360]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 3392]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 3424]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 3456]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 3488]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 3520]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 3552]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 3584]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 3616]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 3648]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 3680]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 3712]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 3744]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 3776]
vpaddq ymm7, ymm7, ymmword ptr [rdi + 3808]
vpaddq ymm0, ymm0, ymmword ptr [rdi + 3840]
vpaddq ymm1, ymm1, ymmword ptr [rdi + 3872]
vpaddq ymm2, ymm2, ymmword ptr [rdi + 3904]
vpaddq ymm3, ymm3, ymmword ptr [rdi + 3936]
vpaddq ymm4, ymm4, ymmword ptr [rdi + 3968]
vpaddq ymm5, ymm5, ymmword ptr [rdi + 4000]
vpaddq ymm6, ymm6, ymmword ptr [rdi + 4032]
vpaddq ymm0, ymm0, ymm4
vpaddq ymm1, ymm1, ymm5
vpaddq ymm2, ymm2, ymm6
vpaddq ymm3, ymm3, ymm7
vpaddq ymm0, ymm0, ymm2
vpaddq ymm1, ymm1, ymm3
vpaddq ymm0, ymm0, ymm1
vextracti128 xmm1, ymm0, 1
vpaddq xmm0, xmm0, xmm1
vpsrldq xmm1, xmm0, 8
vpaddq xmm0, xmm0, xmm1
vmovq rax, xmm0
add rax, rcx
vzeroupper
ret
form_aligned_dispatch_fixed:
jmp form_fixed_sum
form_aligned_dispatch_hi:
test dil, 8
jnz form_aligned_peel1
form_aligned_peel2:
mov rcx, qword ptr [rdi + 0]
add rcx, qword ptr [rdi + 8]
add rcx, qword ptr [rdi + 4080]
add rcx, qword ptr [rdi + 4088]
add rdi, 16
jmp form_aligned_vectors
form_aligned_peel1:
mov rcx, qword ptr [rdi + 0]
add rcx, qword ptr [rdi + 4072]
add rcx, qword ptr [rdi + 4080]
add rcx, qword ptr [rdi + 4088]
add rdi, 8
jmp form_aligned_vectors
.size form_aligned_sum, .-form_aligned_sum
