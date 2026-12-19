import FormLang.Machine.BootElf
import FormLang.Machine.Refine

/-! The verified text need not come from a trusted assembler or linker. Its
code view is the very segment installed at the boot address. All offsets in
Site are virtual byte addresses, not file offsets or instruction indices. -/
namespace FormLang.Machine.Proc

abbrev File := Array UInt8

def codeView (f : File) (mem : Nat → Nat) : Code :=
  let stop := 0x100000 + BootElf.textSize f
  ⟨0x100000, stop, fun p => if 0x100000 ≤ p ∧ p < stop then mem p else 0⟩

def text (f : File) := codeView f (fun p => (f[4096+(p-0x100000)]?.getD 0).toNat)

theorem loaded {f} (elf : BootElf.accept f = true) (before : Nat → Nat) :
    codeView f (BootElf.load f before) = text f := by
  simp only [text, codeView, Code.mk.injEq, true_and]
  funext p
  split
  case isFalse => rfl
  exact (show BootElf.load f before p = _ from by
    have e := BootElf.text elf before (i := p - 0x100000) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 0x100000 ≤ p)] at e)

structure Site where
  owner : String
  pc : Nat
  fall : Nat
  stmt : Stmt
  deriving Repr, Inhabited

def Site.cost (s : Site) := (lower s.stmt).cost

def Site.valid (s : Site) (code : Code) : Bool :=
  verify code s.pc s.stmt == some s.fall

def chain (code : Code) (pc : Nat) : List Site → Bool
  | [] => pc == code.limit
  | s::ss => if pc == s.pc && s.valid code then chain code s.fall ss else false

theorem chain_cons {code pc s ss} : chain code pc (s::ss) = true ↔
    pc = s.pc ∧ verify code s.pc s.stmt = some s.fall ∧ chain code s.fall ss = true := by
  simp [chain, Site.valid, and_assoc]

variable {code : Code} {pc : Nat} {ss : List Site} {s : Site}

theorem valid_of_chain (h : chain code pc ss = true) (mem : s ∈ ss) :
    verify code s.pc s.stmt = some s.fall := by
  induction ss generalizing pc with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨_,v,rest⟩ := chain_cons.mp h
    rcases List.mem_cons.mp mem with rfl|m
    · exact v
    exact ih rest m

theorem chain_le (h : chain code pc ss = true) : pc ≤ code.limit := by
  induction ss generalizing pc with
  | nil => simp [chain] at h; omega
  | cons a as' ih =>
    obtain ⟨rfl,v,rest⟩ := chain_cons.mp h
    exact Nat.le_trans (Nat.le_of_lt (advances v)) (ih rest)

theorem range_of_chain (h : chain code pc ss = true) (mem : s ∈ ss) :
    pc ≤ s.pc ∧ s.pc < s.fall ∧ s.fall ≤ code.limit := by
  induction ss generalizing pc with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨rfl,v,tail⟩ := chain_cons.mp h
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨Nat.le_refl _,advances v,chain_le tail⟩
    have ⟨bound,rest⟩ := ih tail m
    exact ⟨Nat.le_trans (Nat.le_of_lt (advances v)) bound, rest⟩

/-- No gap can conceal an additional executable instruction, and no two
source operations claim overlapping ranges. -/
theorem covered (h : chain code pc ss = true) {a : Nat} (lo : pc ≤ a) (hi : a < code.limit) :
    ∃ s ∈ ss, s.pc ≤ a ∧ a < s.fall ∧ ∀ t ∈ ss, t.pc ≤ a → a < t.fall → t = s := by
  induction ss generalizing pc with
  | nil => simp [chain] at h; omega
  | cons s ss ih =>
    obtain ⟨rfl,_,rest⟩ := chain_cons.mp h
    by_cases hq : a < s.fall
    · refine ⟨s,by simp,lo,hq,?_⟩
      intro t m ht _
      rcases List.mem_cons.mp m with rfl | mem
      · rfl
      have := (range_of_chain rest mem).1
      omega
    obtain ⟨u,m,ul,uh,only⟩ := ih rest (by omega)
    refine ⟨u,List.mem_cons_of_mem _ m,ul,uh,?_⟩
    intro t mt tl th
    rcases List.mem_cons.mp mt with rfl|mt
    · omega
    exact only t mt tl th

theorem linked {f before} (elf : BootElf.accept f = true)
    (ok : chain (text f) pc ss = true) (mem : s ∈ ss) (t : CPU) :
    Option.Rel Agrees (run (codeView f (BootElf.load f before)) s.cost s.pc t)
      (s.stmt.eval s.fall t.f t.r) := by
  rw [loaded elf]
  exact refine (valid_of_chain ok mem) t

end FormLang.Machine.Proc
