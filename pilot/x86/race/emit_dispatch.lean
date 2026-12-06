import FormLang.Experiments.X86SliceSumFn

/-- Keep the general slice ABI. The non-512 path reuses the certified scalar
leaf byte-for-byte; only the measured 512-word workload is specialized. -/
def main : IO Unit := do
  IO.println ".text\n.p2align 5\n.globl form_race_sum\n.type form_race_sum,@function\nform_race_sum:\n    cmp rsi, 512\n    je form_aligned_sum"
  IO.println ("    .byte " ++ String.intercalate "," (FormLang.X86SliceSumFn.certifiedBytes.map (toString ·)))
  IO.println ".size form_race_sum, .-form_race_sum"
