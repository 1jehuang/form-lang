import FormLang.Architecture.ServicePlatformYieldCall
import FormLang.Architecture.ServicePlatformYieldSpill
import FormLang.Architecture.ServicePlatformIntDma

namespace FormLang.Architecture.ServicePlatformYieldImage
open Backend.X64
open BootByteWalk (word)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldSpill (regs)
open ServicePlatformYieldCall (argsAt)
open BootPair (token)
open BootInterrupt (frame)
open BootWrapped (stack)
open ServicePlatformInitBytes (byte readback)

structure Image (o : Output) (e : Event) (w : XSt) (job : Bool := false) : Prop where
  slot : w.m.mem (token job) = (token job)
  result : w.m.mem 0x101130 = token (!job)
  ra : w.m.mem (stack job) = 0x100326
  spills : ∀ i (hi : i < regs.length), w.m.mem ((stack job)-8*(i+1)) = (argsAt job o e).r regs[i]
  pushed : ∀ k (hk : k < BootInterrupt.regs.length),
    w.m.mem ((frame job + 120)-8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k]
  unchanged : ∀ a, a%8 = 0 → (a < stack job - 48 ∨ (frame job + 120) ≤ a) →
    a ≠ (token job) → a ≠ 0x101130 → w.m.mem a = word e.ram a

variable {o o' : Output} {e q : Event} {w v : XSt}

private theorem saved_eq (job : Bool)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (n : Nat) (hn : n < regs.length) : (argsAt job o e).r regs[n] = (argsAt job o' q).r regs[n] := by
  change n < 6 at hn
  rcases n with _|_|_|_|_|_|n
  · rfl
  · exact reg 5 (by decide)
  · exact reg 12 (by decide)
  · exact reg 13 (by decide)
  · exact reg 14 (by decide)
  · exact reg 15 (by decide)
  · omega

/-- The 22 overwritten stack words are exactly six ABI spills, one return
address, then fifteen interrupt pushes. The hardware words lie above them. -/
theorem stack_cases_at (job : Bool) {p : Nat} (ha : p%8 = 0) (lo : stack job - 48 ≤ p) (hi : p < (frame job + 120)) :
    (∃ n < regs.length, p = (stack job)-8*(n+1)) ∨ p = (stack job) ∨
    (∃ k < BootInterrupt.regs.length, p = (frame job + 120)-8*(k+1)) := by
  have align : stack job % 8 = 0 := by cases job <;> decide
  have top : frame job + 120 = stack job + 128 := by cases job <;> decide
  by_cases h : p < (stack job)
  · exact .inl ⟨((stack job)-p)/8-1,by change _ < 6; omega,by omega⟩
  by_cases r : p = (stack job)
  · exact .inr (.inl r)
  exact .inr (.inr ⟨((frame job + 120)-p)/8-1,by change _ < 15; omega,by omega⟩)

theorem stack_cases {p : Nat} (ha : p%8 = 0) (lo : 0x10cf18 ≤ p) (hi : p < 0x10cfc8) :
    (∃ n < regs.length, p = 0x10cf48-8*(n+1)) ∨ p = 0x10cf48 ∨
    (∃ k < BootInterrupt.regs.length, p = 0x10cfc8-8*(k+1)) :=
  stack_cases_at false ha lo hi

private theorem stack_eq (job : Bool) (i : Image o e w job) (j : Image o' q v job)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (p : Nat) (ha : p%8 = 0) (lo : stack job - 48 ≤ p) (hi : p < (frame job + 120)) :
    w.m.mem p = v.m.mem p := by
  rcases stack_cases_at job ha lo hi with ⟨n,hn,h⟩ | h | ⟨k,hk,h⟩
  · rw [h, i.spills n hn, j.spills n hn]
    exact saved_eq job reg n hn
  · rw [h, i.ra,j.ra]
  · rw [h, i.pushed k hk, j.pushed k hk]
    exact reg _ (List.getElem_mem hk)

theorem merge_at (job : Bool) {o o' e q w v dev} (i : Image o e w job) (j : Image o' q v job)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (eq : e.ram = ServicePlatformDma.merge q.ram dev) :
    byte w = ServicePlatformDma.merge (byte v) dev := by
  funext a
  let p := a-a%8
  have ha : p%8 = 0 := by omega
  by_cases h : p = (token job) ∨ p = 0x101130 ∨ (stack job - 48 ≤ p ∧ p < (frame job + 120))
  · have inside : ServicePlatform.reserved a := by
      unfold ServicePlatform.reserved
      have bounds : 0x100000 ≤ token job ∧ token job < 0x7ffff8 ∧
          0x100000 ≤ stack job - 48 ∧ frame job + 120 < 0x7ffff8 := by cases job <;> decide
      omega
    have same : w.m.mem p = v.m.mem p := by
      rcases h with h|h|⟨lo,hi⟩
      · rw [h, i.slot, j.slot]
      · rw [h, i.result, j.result]
      · exact stack_eq job i j reg p ha lo hi
    rw [ServicePlatformDma.inside _ _ a inside, byte, byte, same]
  have out : p < stack job - 48 ∨ (frame job + 120) ≤ p := by omega
  rw [readback _ w a (i.unchanged p ha out (by omega) (by omega)), eq]
  unfold ServicePlatformDma.merge
  split
  · exact (readback _ v a (j.unchanged p ha out (by omega) (by omega))).symm
  · rfl

theorem merge {o o' e q w v dev} (i : Image o e w) (j : Image o' q v)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (eq : e.ram = ServicePlatformDma.merge q.ram dev) :
    byte w = ServicePlatformDma.merge (byte v) dev :=
  merge_at false i j reg eq

#print axioms stack_cases_at
#print axioms stack_cases
#print axioms merge_at
#print axioms merge
end FormLang.Architecture.ServicePlatformYieldImage
