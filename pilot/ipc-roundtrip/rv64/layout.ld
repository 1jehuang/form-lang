ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .kernel : { *(.text*) *(.rodata*) *(.data*) }
  . = ALIGN(4096);
  .a : { a_code = .; *(.task_a) }
  ASSERT(SIZEOF(.a) <= 4096, "A text overflow")
  . = ALIGN(4096); a_data = .; . += 4096;
  .b : { b_code = .; *(.task_b) }
  ASSERT(SIZEOF(.b) <= 4096, "B text overflow")
  . = ALIGN(4096); b_data = .;
}
/* Absolute PMP addresses for aligned 4 KiB NAPOT regions. */
a_rx = (ABSOLUTE(a_code) >> 2) | 511;
b_rx = (ABSOLUTE(b_code) >> 2) | 511;
a_rw = (ABSOLUTE(a_data) >> 2) | 511;
b_rw = (ABSOLUTE(b_data) >> 2) | 511;
