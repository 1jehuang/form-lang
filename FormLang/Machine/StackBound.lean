import FormLang.Machine.DepthData
import FormLang.Machine.Preflight

/-! Stack accounting on the real call chain, not on total instructions
    or total invocations. A 336 byte surcharge is paid only for an open
    invocation on a marked edge. Recursion, including mutual recursion,
    is not discarded. No acyclicity or termination premise. -/
namespace FormLang.Machine.StackBound
open Proc Spine Supervisor GateOrigins StackRank

/-- A sequence of physical links, witnessed by the saved BP and return
    address of each live caller, in strictly increasing stack order.
    The count includes only the marked return sites; other frames still
    have to be present, in the correct order and inside the bounds. -/
inductive Chain (k : Kernel.Image) (top : Nat) (m : RAM) : Word → Nat → Nat → Nat → Prop where
  | boot {bp} : Chain k top m bp top 0x10020b 0
  | trap {bp} : Chain k top m bp top 0x1004bd 0
  | call {s : Site} {q vs} {bp : Word} {sp n : Nat} :
      s ∈ k.sites → s.stmt = .call q vs → sp ≤ bp.toNat → bp.toNat + 16 ≤ top →
      Chain k top m (prev m bp) (bp.toNat+16) (cont m bp) n →
      Chain k top m bp sp s.fall (n + if cut k s q then 1 else 0)

/-- Read the return slot of an incoming or an established frame. -/
def Live (k : Kernel.Image) (top : Nat) (g : Frame) (n : Nat) :=
  (floor ≤ g.sp.toNat ∧ g.sp.toNat + 8 ≤ top ∧
    Chain k top g.mem g.bp (g.sp.toNat+8) (readLE g.mem g.sp 8).toNat n) ∨
  (floor ≤ g.sp.toNat ∧ g.sp.toNat ≤ g.bp.toNat ∧ g.bp.toNat + 16 ≤ top ∧
    Chain k top g.mem (prev g.mem g.bp) (g.bp.toNat+16) (cont g.mem g.bp) n)

def Shallow (k : Kernel.Image) (top : Nat) (g : Frame) :=
  ∀ n, Live k top g n → n ≤ 773

variable {k : Kernel.Image} {sz : Sizes} {b : Price} {top : Nat} {m : RAM}
    {bp sp : Word} {pc q : Nat} {g : Frame} {name : String}

private theorem saved (ok : Ceiling top) (hi : bp.toNat + 16 ≤ top) :
    (bp + 8 + 8).toNat = bp.toNat + 16 := by
  have := ok.small
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat]; omega

private theorem earned (good : Good k b) (size : Sized k sz) (entry : Owner k name pc) :
    16 + (frameSize (sz name)).toNat + b.body name ≤ b.entry pc := by
  obtain ⟨s,ms,rfl,rfl,a,n,e⟩ := entry
  have fit := size s ms
  rw [e] at fit
  rw [← (SlotFit.enter fit).1]
  exact good.entry s ms a n e

/-- The *same* count both pays for the actual frames and decreases the
    source-data rank. This avoids identifying two abstract call histories. -/
theorem accounted (good : Good k b) (size : Sized k sz) (sm : Ceiling top)
    (chain : Back k sz top m bp sp pc q) :
    ∃ n, Chain k top m bp sp.toNat pc n ∧ top + b.entry q ≤ sp.toNat + 1800 + 336*n ∧
      (DepthGraph.accept k = true → DepthData.Records k m bp pc →
        n + DepthData.credit k m bp pc (DepthGraph.classify k q) ≤ 4) := by
  induction chain with
  | start bp e => subst top; exact ⟨0,.boot, Nat.add_le_add_left good.start _,
      fun _ _ => by rw [Nat.zero_add]; exact DepthData.credit_le ..⟩
  | trap bp e => subst top; exact ⟨0,.trap, Nat.add_le_add_left good.trap _,
      fun _ _ => by rw [Nat.zero_add]; exact DepthData.credit_le ..⟩
  | @call s q vs bp sp prior ms call lay own _ ih =>
    obtain ⟨_,szEq,hi⟩ := lay
    obtain ⟨n,links,bound,remaining⟩ := ih
    rw [saved sm hi] at links bound
    refine ⟨_,.call ms call (by omega) hi links,?_,?_⟩
    · have entry := earned good size own
      have price := good.call s ms q vs call
      cases e : cut k s q <;> simp only [e, Bool.false_eq_true, ite_false, ite_true] at price ⊢ <;> omega
    · intro ok data
      have older := remaining ok (DepthData.previous data ms call)
      have step := DepthData.charge_le ok data ms call own
      omega

theorem paid (good : Good k b) (size : Sized k sz) (sm : Ceiling top)
    (chain : Back k sz top m bp sp pc q) :
    ∃ n, Chain k top m bp sp.toNat pc n ∧ top + b.entry q ≤ sp.toNat + 1800 + 336*n := by
  obtain ⟨n,c,v,_⟩ := accounted good size sm chain
  exact ⟨n,c,v⟩

def Pending (k : Kernel.Image) (g : Frame) :=
  DepthData.Records k g.mem g.bp (readLE g.mem g.sp 8).toNat

def Suspended (k : Kernel.Image) (g : Frame) :=
  DepthData.Records k g.mem (prev g.mem g.bp) (cont g.mem g.bp)

theorem arriving (good : Good k b) (size : Sized k sz) (sm : Ceiling top)
    (inc : Incoming k sz top g q) :
    ∃ n, Live k top g n ∧ top + b.entry q ≤ g.sp.toNat + 8 + 1800 + 336*n ∧
      (DepthGraph.accept k = true → Pending k g → n ≤ 4) := by
  obtain ⟨lo,hi,h⟩ := inc
  obtain ⟨n,c,u,rank⟩ := accounted good size sm h
  have up := sm.small
  have eq : (g.sp + 8).toNat = g.sp.toNat + 8 := by
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat]; omega
  rw [eq] at c u
  exact ⟨n,.inl ⟨lo,hi,c⟩,u,fun ok r => Nat.le_trans (Nat.le_add_right ..) (rank ok r)⟩

theorem running (good : Good k b) (size : Sized k sz) (sm : Ceiling top)
    (act : Active k sz top g name) :
    ∃ n, Live k top g n ∧ top + b.body name ≤ g.sp.toNat + 1800 + 336*n ∧
      (DepthGraph.accept k = true → Suspended k g → n ≤ 4) := by
  obtain ⟨⟨lo,fit,hi⟩,q,own,h⟩ := act
  obtain ⟨n,c,u,rank⟩ := accounted good size sm h
  rw [saved sm hi] at c u
  have := earned good size own
  exact ⟨n,.inr ⟨lo,by omega,hi,c⟩,by omega,fun ok r => Nat.le_trans (Nat.le_add_right ..) (rank ok r)⟩

end FormLang.Machine.StackBound
