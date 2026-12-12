ENTRY(_start)
SECTIONS {
    . = 1M;
    .multiboot : { KEEP(*(.multiboot)) }
    .text : { *boot.o(.text) *dispatch.o(.text) }
    .rodata : { *(.rodata .rodata.*) }
    .data ALIGN(4096) : { *(.data .data.*) }
    .bss : { *(.bss .bss.*) }
    ASSERT(. <= 2M, "kernel exceeds supervisor map")
    .user 2M : { *(.user) *payload.o(.text) }
    ASSERT(form_carve >= 2M && form_carve < 2M + 4096, "bad user entry")
    ASSERT(SIZEOF(.user) <= 4096, "user text exceeds one page")
}
