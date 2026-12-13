import FormLang.Experiments.MyersSimd
import Std.Tactic.BVDecide

namespace FormLang.Levenshtein.Fused

/-- One text, 2..5 blocks. YMM0..9 retain each block's vertical state;
    YMM14/13 are the two incoming horizontal top bits. YMM10/15 keep the
    unshifted outgoing masks alive until both incoming bits are consumed. -/
def sweep (tag : String) (depth : Fin 6) : String := Id.run do
  let name := s!"{tag}fused{depth.val}"
  let mut code := s!".p2align 5\n.globl {name}\n{name}:\n"
  for b in [:depth.val] do
    let p := 2*b
    let m := p+1
    code := code ++ s!"vpcmpeqd ymm{p}, ymm{p}, ymm{p}\nvpxor ymm{m}, ymm{m}, ymm{m}\n"
  code := code ++ s!"cmp rdi, rsi\nje {name}_end\n.p2align 5\n{name}_loop:\n" ++
    x86! { movzx eax, "byte ptr [rdi]"; inc rdi; shl eax, 5; }
  for b in [:depth.val] do
    let part := s!"vmovdqa ymm10, [rdx+rax+{8192*b}]\n" ++
      x86! { vpor ymm11, ymm10, neg; } ++
      (if b == 0 then "" else x86! { vpor ymm10, ymm10, ymm13; }) ++ x86! {
        vpand ymm15, ymm10, pos;
        vpor ymm10, ymm10, pos;
        vpaddq ymm12, ymm15, pos;
        vpor ymm10, ymm10, ymm12;
        vpandn ymm12, ymm12, pos;
        vpandn ymm10, neg, ymm10;
        vpor ymm15, ymm15, ymm12;
        vpaddq neg, ymm10, ymm10;
        vpaddq pos, ymm15, ymm15;
      } ++ (if b == 0 then "" else x86! { vpor neg, neg, ymm14; vpor pos, pos, ymm13; }) ++
      (if b+1 == depth.val then "" else x86! { vpsrlq ymm14, ymm10, 63; vpsrlq ymm13, ymm15, 63; }) ++
      x86! { vpandn pos, pos, ymm11; vpandn pos, pos, neg; vpandn neg, neg, ymm11; }
    code := code ++ ((part.replace "pos" s!"ymm{2*b}").replace "neg" s!"ymm{2*b+1}")
  code := code ++ s!"cmp rdi, rsi\njne {name}_loop\n{name}_end:\n"
  for r in [:2 * depth.val] do
    code := code ++ s!"vmovdqa [r8+{32*r}], ymm{r}\n"
  return code ++ "vzeroupper\nret\n"

def append (dir : System.FilePath) : IO Unit := do
  for (file, tag) in [("native.s",""),("sys_simd.s","sys_"),("asm_simd.s","asm_")] do
    let h ← IO.FS.Handle.mk (dir / file) .append
    h.putStr "# fused kernels\n"
    for n in ([2,3,4,5] : List (Fin 6)) do h.putStr (sweep tag n)

/-- Concatenating two adjacent 64-bit masks before shifting gives exactly
    the low-to-high register handoff, for either horizontal difference. -/
theorem handoff (lo hi : BitVec 64) :
    ((hi ++ lo) <<< 1) = (((hi <<< 1) ||| (lo >>> 63)) ++ (lo <<< 1)) := by
  bv_decide

/-- Alternate tail discovered by GPU screening. Valid only when the second
    shifted horizontal bit implies the first, as in MyersEncoding.invariant. -/
theorem alternative (a b x : BitVec 256) (h : b &&& a = b) :
    ((~~~x &&& a) ||| b) = (~~~(~~~b &&& x) &&& a) := by bv_decide

end FormLang.Levenshtein.Fused

namespace FormLang.Levenshtein.Windows

/-- Text t consumes pattern lanes t through t+3 in a six-lane cache line.
    Its four predecessors around the nine-word circle are the patterns. -/
def edges : List (Nat × Nat) :=
  [0,3,6].flatMap fun r => (List.range 3).flatMap fun t =>
    (List.range 4).map fun k =>
      let i := (r+t+k)%9
      let j := (r+t+4)%9
      (min i j, max i j)

/-- All unordered pairs exactly once. This finite certificate is for the
    schedule, not for C++ buffer handling or native instruction semantics. -/
theorem coverage : edges.length = 36 ∧ edges.Nodup ∧
    edges.all (fun (i,j) => i < j && j < 9) = true := by decide

theorem withinLine (t : Fin 3) (k : Fin 4) : 8*(t.val + k.val)+8 ≤ 64 := by omega

/-- Change only the profile stride and the three unaligned load windows.
    Keep the carry layout, text pointers, and vector recurrence unchanged. -/
def specialize (code : String) : String := Id.run do
  let code := (code.replace "triple_" "windows_").replace "shl eax, 5" "shl eax, 6"
  let [a,b,c,d] := code.splitOn "[rdx+rax]" | return panic! "expected three profile lookups"
  return a ++ "[rdx+rax]" ++ b ++ "[rdx+rax+8]" ++ c ++ "[rdx+rax+16]" ++ d

def append (dir : System.FilePath) : IO Unit := do
  for (file, tag) in [("native.s",""),("sys_simd.s","sys_"),("asm_simd.s","asm_")] do
    let h ← IO.FS.Handle.mk (dir / file) .append
    h.putStr "# overlapping windows\n"
    for (first,last) in [(true,true),(true,false),(false,false),(false,true)] do
      let name := tag ++ "pair_" ++ (if first then "first" else "next") ++
        (if last then "_last" else "")
      let body := if tag == "" then sweep true first last else
        let program := if tag == "sys_" then Simd.sysLoop else Simd.asmLoop
        Simd.render name (program true first last)
      h.putStr (specialize (expandStreams 3 body))

end FormLang.Levenshtein.Windows

namespace FormLang.Levenshtein.Stagger

/-- Four independent one-block sweeps, longest stream first. RCX holds
    endpoints relative to RDI, ordered shortest through longest. Each phase
    drops the last live register pair but leaves its final state untouched.
    One-block steps never touch YMM7/8 (the fourth state) as carry scratch. -/
def emitLoop (tag : String) (bits : Nat) : String := Id.run do
  let name := s!"{tag}stagger_{bits}"
  let mut code := ""
  let mut finish := ""
  for n in [4,3,2,1] do
    let paired := n > 1
    let body := if tag == "" then sweep paired true true else
      let program := if tag == "sys_" then Simd.sysLoop else Simd.asmLoop
      Simd.render (if paired then "pair_first_last" else "lev_first_last") (program paired true true)
    let source := expandStreams n (if bits == 64 then body else narrow body bits)
    let [entry, middle, loopTail] := source.splitOn "cmp rdi, rsi" | return panic! "loop shape"
    let [_, after] := loopTail.splitOn "_done:\n" | return panic! "missing epilogue"
    let [_, step] := middle.splitOn "_loop:\n" | return panic! "missing loop"
    if n == 4 then
      let [_, init] := entry.splitOn ":\n" | return panic! "missing prologue"
      code := s!".p2align 5\n.globl {name}\n{name}:\n" ++ init
      finish := after
    let phase := s!"{name}_p{n}"
    code := code ++ s!"mov rsi, [rcx+{8*(4-n)}]\ncmp rdi, rsi\nje {phase}_done\n{phase}_loop:\n" ++
      step ++ s!"cmp rdi, rsi\njne {phase}_loop\n{phase}_done:\n"
  return code ++ finish

def append (dir : System.FilePath) : IO Unit := do
  for (file,tag) in [("native.s",""),("sys_simd.s","sys_"),("asm_simd.s","asm_")] do
    let h ← IO.FS.Handle.mk (dir / file) .append
    h.putStr "# staggered sweeps\n"
    for bits in [64,32,16] do h.putStr (emitLoop tag bits)

/-- For arbitrary lengths, each stream consumes exactly its own input.
    No padding. Empty phases (including ties) leave accumulated state intact. -/
theorem endpoints (a b c d : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    a + (b-a) = b ∧ a + (b-a) + (c-b) = c ∧ a + (b-a) + (c-b) + (d-c) = d ∧
    4*a + 3*(b-a) + 2*(c-b) + (d-c) = a+b+c+d := by omega

/-- Repartitioning a stream never changes its terminal state. -/
theorem resume {α β : Type} (step : α → β → α) (init : α) (a b c d : List β) :
    (((a.foldl step init |> b.foldl step) |> c.foldl step) |> d.foldl step) =
      (a ++ b ++ c ++ d).foldl step init := by simp [List.foldl_append]

end FormLang.Levenshtein.Stagger
