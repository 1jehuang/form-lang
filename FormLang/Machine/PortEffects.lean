import FormLang.Machine.Ports
import FormLang.Machine.RepCall

namespace FormLang.Machine.PortEffects
open Proc Ports

/-- Conservative byte exclusion, with modular addresses. Even a failed
entropy request can spill BX and write a partial destination prefix. -/
def Away (t : CPU) (a : Word) : Primitives.Op → Prop
  | .memory h => RepCall.Away t a h
  | .control .save => 512 ≤ (a - t.r .di).toNat
  | .entropy => (∀ j < (t.r .si).toNat, a ≠ t.r .di + UInt64.ofNat j) ∧
      (t.r .si ≠ 0 → ∀ j < 8, t.f.sp - 8 + UInt64.ofNat j ≠ a)
  | _ => True

theorem frame (b : Bank) (i : Input) (t : CPU) (o : Primitives.Op) (a : Word)
    (sep : Away t a o) : (eval b i t o).mem a = t.f.mem a := by
  cases o with
  | memory h => exact RepCall.unchanged t h a sep
  | control c => cases c <;> first | rfl | exact RawControl.saveFrame _ _ _ _ _ sep
  | entropy =>
    simp only [Away] at sep
    simp only [eval]
    rw [RawEntropy.prefix_frame]
    · unfold RawEntropy.saved
      split
      · rfl
      · exact write_away _ _ _ _ _ (sep.2 ‹_›)
    · intro j hj
      apply sep.1 j
      rcases RawEntropy.contract i.ecx i.rnd (t.r .si) with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
  | _ => rfl

/-- Any protected text or data span, including the saved continuation. -/
def Safe (t : CPU) (o : Primitives.Op) (base : Word) (n : Nat) :=
  ∀ j < n, Away t (base + UInt64.ofNat j) o

theorem span (b : Bank) (i : Input) (t : CPU) (o : Primitives.Op) (base : Word) (n : Nat)
    (sep : Safe t o base n) : ∀ j < n,
    (eval b i t o).mem (base + UInt64.ofNat j) = t.f.mem (base + UInt64.ofNat j) :=
  fun j hj => frame b i t o _ (sep j hj)

theorem read (b : Bank) (i : Input) (t : CPU) (o : Primitives.Op) (base : Word) (n : Nat)
    (sep : Safe t o base n) : readLE (eval b i t o).mem base n = readLE t.f.mem base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, frame b i t o base (by simpa using sep 0 (by omega)), ih]
    intro j hj
    rw [UInt64.add_assoc, UInt64.add_comm 1]
    simpa [UInt64.ofNat_add] using sep (j+1) (by omega)

theorem returnPC {b : Bank} {i : Input} {t : CPU} {o : Primitives.Op} {e : Effect}
    {ax : Option Word} (he : eval b i t o = e) (_ret : e.action = .ret ax)
    (sep : Safe t o t.f.sp 8) : readLE e.mem t.f.sp 8 = readLE t.f.mem t.f.sp 8 := by
  subst e
  exact read b i t o _ _ sep

end FormLang.Machine.PortEffects
