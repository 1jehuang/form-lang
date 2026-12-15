/* Keep unprivileged text on its own RX page. The controller is neither a
   tenant payload nor part of the two-slot template's proof certificate. */
SECTIONS {
    .controller ALIGN(4096) : { *(.cleanup) *(.controller) }
    upper_words = (ADDR(.controller) - dataB) / 8;
    ASSERT(ADDR(.bss) == 0x117000, "unexpected service BSS placement")
    ASSERT(ADDR(.controller) + SIZEOF(.controller) <= 2M, "controller outside supervisor map")
    ASSERT(dataA == 0x107000 && stackA == 0x108000, "arena A placement")
    ASSERT(dataB == 0x111000 && stackB == 0x112000, "arena B placement")
}
INSERT AFTER .bss;
