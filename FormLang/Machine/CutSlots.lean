import FormLang.Machine.StackBound

namespace FormLang.Machine.CutSlots
open Proc Spine Supervisor GateOrigins StackRank StackBound

def Charged (k : Kernel.Image) (m : RAM) (p : Nat) :=
  ∃ s ∈ k.sites, ∃ q vs, s.stmt = .call q vs ∧ cut k s q = true ∧
    (readLE m (UInt64.ofNat p) 8).toNat = s.fall

def Slots (k : Kernel.Image) (top : Nat) (g : Frame) (n : Nat) :=
  ∃ ps : List Nat, ps.length = n ∧ ps.Pairwise (fun a b => a + 16 ≤ b) ∧
    ∀ p ∈ ps, g.sp.toNat ≤ p ∧ p + 8 ≤ top ∧ Charged k g.mem p

variable {k : Kernel.Image} {top n : Nat} {g : Frame} {m : RAM} {bp : Word}

private theorem addr (_sm : Ceiling top) (_hi : bp.toNat + 16 ≤ top) :
    UInt64.ofNat (bp.toNat + 8) = bp + 8 := by
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
  rfl

private theorem collect {sp pc : Nat} (sm : Ceiling top) (c : Chain k top m bp sp pc n)
    (p : Nat) (atSlot : p + 8 = sp)
    (rd : (readLE m (UInt64.ofNat p) 8).toNat = pc) :
    ∃ ps : List Nat, ps.length = n ∧ ps.Pairwise (fun a b => a + 16 ≤ b) ∧
      ∀ x ∈ ps, p ≤ x ∧ x + 8 ≤ top ∧ Charged k m x := by
  induction c generalizing p with
  | boot | trap => exact ⟨[], rfl, .nil, by simp⟩
  | @call s q vs bp sp n ms call lo hi _ ih =>
    obtain ⟨ps,len,ord,all⟩ := ih (bp.toNat + 8) (by omega) (by rw [addr sm hi]; rfl)
    have gap : ∀ x ∈ ps, p + 16 ≤ x := fun x hx => by
      have := (all x hx).1
      omega
    have rest : ∀ x ∈ ps, p ≤ x ∧ x + 8 ≤ top ∧ Charged k m x := fun x hx =>
      ⟨by have := gap x hx; omega, (all x hx).2⟩
    cases e : cut k s q with
    | false => exact ⟨ps, by simp [len], ord, rest⟩
    | true =>
      refine ⟨p :: ps, by simp [len], List.pairwise_cons.mpr ⟨gap, ord⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.le_refl _, by omega, s, ms, q, vs, call, e, rd⟩
      · exact rest x hx

theorem slots (sm : Ceiling top) (live : Live k top g n) : Slots k top g n := by
  rcases live with ⟨_,_,c⟩ | ⟨_,lo,hi,c⟩
  · exact collect sm c g.sp.toNat rfl (by simp)
  · obtain ⟨ps,len,ord,all⟩ := collect sm c (g.bp.toNat + 8) (by omega)
      (by rw [addr sm hi]; rfl)
    exact ⟨ps,len,ord,fun x hx => ⟨by have := (all x hx).1; omega, (all x hx).2⟩⟩

theorem deep (sm : Ceiling top) (h : ¬ Shallow k top g) :
    ∃ n, 774 ≤ n ∧ Slots k top g n := by
  unfold Shallow at h
  obtain ⟨n,h⟩ := Classical.not_forall.mp h
  have live : Live k top g n := Classical.byContradiction fun neg => h fun c => False.elim (neg c)
  have bound : ¬ n ≤ 773 := fun le => h fun _ => le
  exact ⟨n, by omega, slots sm live⟩

end FormLang.Machine.CutSlots
