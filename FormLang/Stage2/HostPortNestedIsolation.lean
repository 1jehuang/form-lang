import FormLang.Stage2.HostPortNestedStack

/-!
# What may alias the nested host's private stack?

`Returned.frame` exempts *any* byte writable below the inner CALL slot
and classified private by the inner host. `Deep` on a finite segment
alone cannot rule out a second mapping further down that reaches a saved
GPR or an outer home. Require nonaliasing of successful translations, not
their existence. This assumption is needed only on return and passes to
further nested calls without assuming a bound on their number.
-/
namespace FormLang.Stage2.HostPort.Nested
open Hardware.MemoryAccess
open LinuxSeed (hostBase hostWords)
open LinuxExec (bank)
open Deep (Cell places)

structure Isolated (w : Window) : Prop where
  protectedSlots : ∀ {a p}, hostBase + 8*hostWords ≤ a → a < w.sp-8 →
    check w.env .write a = .ok p → p ∉ w.ps w.sp ∧ p ∉ w.ps (w.sp-8) ∧
      ∀ r, r ≤ 26 → p ∉ w.ps (bank w.sp r)
  inj : ∀ {a b p}, hostBase + 8*hostWords ≤ a → a < w.sp-8 → check w.env .write a = .ok p →
    hostBase + 8*hostWords ≤ b → b < w.sp-8 → check w.env .write b = .ok p → a = b

namespace Isolated
variable {w : Window} {a p : Nat} (iso : Isolated w) (d : Deep w 256)

private theorem below (hi : a < d.host.sp-8) : a < w.sp-8 := by
  rw [d.host_cut] at hi; exact Nat.lt_of_lt_of_le hi (Nat.sub_le ..)

include iso

private theorem away (lo : hostBase + 8*hostWords ≤ a) (hi : a < d.host.sp-8)
    (ok : check d.host.env .write a = .ok p) :
    ∀ b, w.sp-8-256 ≤ b → b < w.sp-8 → p ≠ stackByte w b := by
  intro b lb hb eq
  rw [d.host_env,eq] at ok
  have same := iso.inj lo (below d hi) ok (Nat.le_trans d.room lb) hb (d.write lb hb)
  rw [d.host_cut] at hi
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hi lb) same

theorem host : Isolated d.host where
  protectedSlots := fun lo hi ok => d.host_protected (iso.away d lo hi ok)
  inj := by
    intro a b p la ha x lb hb y
    rw [d.host_env] at x y
    exact iso.inj la (below d ha) x lb (below d hb) y

theorem outer (inner : Private d.host p) : Private w p := by
  obtain ⟨⟨v,lo,hi,ok⟩,_⟩ := inner
  rw [d.host_env] at ok
  exact ⟨⟨v,lo,below d hi,ok⟩,iso.protectedSlots lo (below d hi) ok⟩

/-- Any byte the dispatch effect must frame is outside the inner host's
arena, bank, dispatch CALL slot and all possible private service writes. -/
theorem outside (ram : OffRAM w p) (fixed : ¬Private w p) : Outside d.host p := by
  refine ⟨d.host_off.mpr ram,?_,?_,fun priv => fixed (iso.outer d priv)⟩
  · intro r hr hp
    rw [d.host_sp,d.host_cell (d.frame.home hr)] at hp
    exact fixed (d.frame.confined (d.frame.home hr) hp).1
  · intro hp
    obtain ⟨v,lo,hi,rfl⟩ := d.slot_within hp
    exact fixed (d.deep lo (by omega))

/-- The save words themselves are private to the outer invocation, so
prove their exclusion separately, from the real translation addresses. -/
theorem saved (ha : Cell w a) (lo : w.sp-32 ≤ a) (hit : p ∈ places w a) : Outside d.host p := by
  refine ⟨d.host_off.mpr (d.frame.confined ha hit).2,?_,d.slot_apart ha hit,?_⟩
  · intro r hr
    rw [d.host_sp,d.host_cell (d.frame.home hr)]
    have := d.host_space
    exact d.frame.separate (d.frame.home hr) ha (.inl (by unfold bank; omega)) p hit
  · rintro ⟨⟨v,lv,hv,ok⟩,_⟩
    obtain ⟨b,lb,hb,eq⟩ := Deep.within ha hit
    unfold Cell at ha
    exact iso.away d lv hv ok b (by omega) (by omega) eq

end Isolated
end FormLang.Stage2.HostPort.Nested
