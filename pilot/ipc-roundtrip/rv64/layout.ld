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
