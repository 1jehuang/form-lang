import FormLang.Experiments.AvxRaceEmitter

namespace FormLang.AlignedSumRace

/-- Peel in word units. The caller supplies 512 readable, naturally aligned u64s. -/
def headWords (h : Nat) := List.range h
def chunks := List.range 127
def tailWords (h : Nat) := (List.range (4 - h)).map (h + 508 + ·)
def covered (h : Nat) := headWords h ++ chunks.flatMap (fun c =>
  (List.range 4).map (fun i => h + 4*c + i)) ++ tailWords h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exact_coverage : covered 3 = List.range 512 ∧ covered 2 = List.range 512 ∧
    covered 1 = List.range 512 := by decide

private def edges (h : Nat) := Id.run do
  let indices := headWords h ++ tailWords h
  return indices.zipIdx.map (fun (w,i) =>
    s!"{if i == 0 then "mov" else "add"} rcx, qword ptr [rdi + {8*w}]") ++
    [s!"add rdi, {8*h}"]

private def vectorOp (c : Nat) :=
  let reg := s!"ymm{c % 8}"
  let mem := s!"ymmword ptr [rdi + {32*c}]"
  if c < 8 then s!"vmovdqa {reg}, {mem}" else s!"vpaddq {reg}, {reg}, {mem}"

/-- Intel syntax for Rust global_asm!. Local symbols mark the shared body and each peel.
    On naturally aligned inputs, bit 4 clear after excluding zero means offset +8. -/
def asm := String.intercalate "\n" <|
  [".text", ".p2align 5", ".globl form_aligned_sum", ".type form_aligned_sum, @function",
   "form_aligned_sum:", "test dil, 31", "jz form_aligned_dispatch_fixed", "test dil, 16",
   "jnz form_aligned_dispatch_hi", "form_aligned_peel3:"] ++ edges 3 ++
  ["form_aligned_vectors:"] ++ chunks.map vectorOp ++ AvxRaceEmitter.reduction ++
  ["vextracti128 xmm1, ymm0, 1", "vpaddq xmm0, xmm0, xmm1", "vpsrldq xmm1, xmm0, 8",
   "vpaddq xmm0, xmm0, xmm1", "vmovq rax, xmm0", "add rax, rcx", "vzeroupper", "ret",
   "form_aligned_dispatch_fixed:", "jmp form_fixed_sum", "form_aligned_dispatch_hi:",
   "test dil, 8", "jnz form_aligned_peel1", "form_aligned_peel2:"] ++ edges 2 ++
  ["jmp form_aligned_vectors", "form_aligned_peel1:"] ++ edges 1 ++
  ["jmp form_aligned_vectors", ".size form_aligned_sum, .-form_aligned_sum"]

end FormLang.AlignedSumRace
