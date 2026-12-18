/* Mirror the EFI section offsets for an ordinary Linux DSO. Use the same
   Form assembly, NOT a loader for arbitrary EFI programs. After linking,
   the harness compares all executable bytes, including both ABI bridges. */
SECTIONS {
  .formcode ALIGN(4096) : {
    FILL(0xcccccccc)
    Probe.o(.text) Map.o(.text) page.o(.text)
    FILL(0x00000000)
    . = ALIGN(16);
  }
  .formdata ALIGN(4096) : { Probe.o(.data .bss) }
  .formconst ALIGN(4096) : { Probe.o(.rodata) }
  . = ALIGN(4096);
} INSERT BEFORE .text;
