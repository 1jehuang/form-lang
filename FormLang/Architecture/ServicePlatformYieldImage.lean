import FormLang.Architecture.ServicePlatformYieldCall
import FormLang.Architecture.ServicePlatformYieldSpill
import FormLang.Architecture.ServicePlatformIntDma

namespace FormLang.Architecture.ServicePlatformYieldImage
open Backend.X64
open BootByteWalk (word)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldSpill (regs)
open ServicePlatformYieldCall (args)
open ServicePlatformInitBytes (byte readback)

structure Image (o : Output) (e : Event) (w : XSt) : Prop where
  slot : w.m.mem 0x109000 = 0x109000
  result : w.m.mem 0x101130 = 0x113000
  ra : w.m.mem 0x10cf48 = 0x100326
  spills : ∀ i (hi : i < regs.length), w.m.mem (0x10cf48-8*(i+1)) = (args o e).r regs[i]
  pushed : ∀ k (hk : k < BootInterrupt.regs.length),
    w.m.mem (0x10cfc8-8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k]
  unchanged : ∀ a, a%8 = 0 → (a < 0x10cf18 ∨ 0x10cfc8 ≤ a) →
    a ≠ 0x109000 → a ≠ 0x101130 → w.m.mem a = word e.ram a

variable {o o' : Output} {e q : Event} {w v : XSt}

private theorem saved_eq
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (n : Nat) (hn : n < regs.length) : (args o e).r regs[n] = (args o' q).r regs[n] := by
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
theorem stack_cases {p : Nat} (ha : p%8 = 0) (lo : 0x10cf18 ≤ p) (hi : p < 0x10cfc8) :
    (∃ n < regs.length, p = 0x10cf48-8*(n+1)) ∨ p = 0x10cf48 ∨
    (∃ k < BootInterrupt.regs.length, p = 0x10cfc8-8*(k+1)) := by
  by_cases h : p < 0x10cf48
  · exact .inl ⟨(0x10cf48-p)/8-1,by change _ < 6; omega,by omega⟩
  by_cases r : p = 0x10cf48
  · exact .inr (.inl r)
  exact .inr (.inr ⟨(0x10cfc8-p)/8-1,by change _ < 15; omega,by omega⟩)

private theorem stack_eq (i : Image o e w) (j : Image o' q v)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (p : Nat) (ha : p%8 = 0) (lo : 0x10cf18 ≤ p) (hi : p < 0x10cfc8) :
    w.m.mem p = v.m.mem p := by
  rcases stack_cases ha lo hi with ⟨n,hn,rfl⟩ | rfl | ⟨k,hk,rfl⟩
  · rw [i.spills n hn, j.spills n hn]
    exact saved_eq reg n hn
  · rw [i.ra,j.ra]
  · rw [i.pushed k hk, j.pushed k hk]
    exact reg _ (List.getElem_mem hk)

theorem merge {o o' e q w v dev} (i : Image o e w) (j : Image o' q v)
    (reg : ∀ r ∈ BootInterrupt.regs, (e.kernel o.cpu).r r = (q.kernel o'.cpu).r r)
    (eq : e.ram = ServicePlatformDma.merge q.ram dev) :
    byte w = ServicePlatformDma.merge (byte v) dev := by
  funext a
  let p := a-a%8
  have ha : p%8 = 0 := by omega
  by_cases h : p = 0x109000 ∨ p = 0x101130 ∨ (0x10cf18 ≤ p ∧ p < 0x10cfc8)
  · have inside : ServicePlatform.reserved a := by unfold ServicePlatform.reserved; omega
    have same : w.m.mem p = v.m.mem p := by
      rcases h with h|h|⟨lo,hi⟩
      · rw [h, i.slot, j.slot]
      · rw [h, i.result, j.result]
      · exact stack_eq i j reg p ha lo hi
    rw [ServicePlatformDma.inside _ _ a inside, byte, byte, same]
  have out : p < 0x10cf18 ∨ 0x10cfc8 ≤ p := by omega
  rw [readback _ w a (i.unchanged p ha out (by omega) (by omega)), eq]
  unfold ServicePlatformDma.merge
  split
  · exact (readback _ v a (j.unchanged p ha out (by omega) (by omega))).symm
  · rfl

#print axioms merge
end FormLang.Architecture.ServicePlatformYieldImage
