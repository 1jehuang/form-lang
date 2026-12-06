import Std.Tactic.BVDecide

/-! Value model for `experiments/x86-triple/triple.s`. Under System V AMD64,
RDI supplies x and RAX returns the result. Both address and operand sizes are
64 bits. LEA does not read memory. ADD writes arithmetic flags, while LEA
preserves them: equivalence requires those flags to be unobserved. -/
namespace FormLang.X86TripleFusion

abbrev Word := BitVec 64

/-- `lea rax,[rdi+rdi]` followed by `add rax,rdi`. -/
def separate (x : Word) : Word := (x + x) + x

/-- `lea rax,[rdi+rdi*2]` uses a scaled index. -/
def fused (x : Word) : Word := x + (x <<< 1)

theorem sameReturn (x : Word) : separate x = fused x := by
  unfold separate fused
  bv_decide

end FormLang.X86TripleFusion
