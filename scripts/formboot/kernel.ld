ENTRY(_start)
SECTIONS {
    . = 1M;
    .multiboot : { KEEP(*(.multiboot)) }
    .text : { *boot.o(.text) *dispatch.o(.text) *reset.o(.text) }
    .rodata : { *(.rodata .rodata.*) }
    .data ALIGN(4096) : { *(.data .data.*) }
    .bss : { *(.bss .bss.*) }
    .admission ALIGN(4096) : { *kadmission_*.o(.text) }
    ASSERT(. <= 2M, "kernel exceeds supervisor map")
    .user 2M : { *(.user) *payload.o(.text) }
    ASSERT(DEFINED(form_invoke) ? (form_invoke >= 2M && form_invoke < 2M + 4096) : (form_carve >= 2M && form_carve < 2M + 4096), "bad user entry")
    ASSERT(stackA == dataA + 4096 && stackB == dataB + 4096, "non-contiguous private arena")
    ASSERT(SIZEOF(.user) <= 4096, "user text exceeds one page")
}
