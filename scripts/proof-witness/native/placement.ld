/* Preserve the verified paired restore site and supervisor page addresses.
 * Pilot-only C text lives after the boot data rather than moving those pages. */
SECTIONS {
    .controller ALIGN(4096) : { *(.cleanup) *(.controller) }
    ASSERT(ADDR(.bss) == 0x117000 && SIZEOF(.bss) == 0x5600, "terminal wipe BSS mismatch")
    ASSERT(ADDR(.controller) == 0x11d000, "terminal wipe code drift")
    ASSERT(ADDR(.controller) + SIZEOF(.controller) <= 2M, "controller outside supervisor map")
    ASSERT(dataA == 0x107000 && stackA == 0x108000, "pilot arena drift")
    ASSERT(dataB == 0x111000 && stackB == 0x112000, "peer arena drift")
}
INSERT AFTER .bss;
