import FormLang.Architecture.ServicePilotPrefixTimer

/-! Successful pilot data steps retain the live page walk and expose the actual
translation cache. A/D updates are allowed on table bytes. -/
namespace FormLang.Architecture.ServicePilotTickMemory
open BootCacheWalk (Ready)
open ServicePilotWitnessElf (pilot)
open ServicePilotDeliveredAD (OffTables fillAD_off)
open ServicePilotStackResidue (xlate_reach reach_not_table)

theorem frame {s : X86.MSt} (h : Ready pilot .a s) (va : Nat) (wr : Bool) :
    ∀ a, OffTables a → (X86.xlate s va wr).2.2.2 a = s.mem a := by
  intro a off
  unfold X86.xlate
  split
  · rfl
  split
  · rfl
  exact fillAD_off h.live h.psc _ _ off

theorem read {s : X86.MSt} {rd ra p : Nat} (h : Ready pilot .a s)
    (tr : (X86.xlate s (s.reg ra) false).1 = some p) :
    let u := (X86.step (.ld rd ra) s).1
    Ready pilot .a u ∧ u.reg = X86.upd s.reg rd (s.mem p) ∧
      u.tlb = (X86.xlate s (s.reg ra) false).2.1 ∧ u.pkru = s.pkru ∧
      ∀ a, OffTables a → u.mem a = s.mem a := by
  refine ⟨h.load rd ra, ?_⟩
  have m := frame h (s.reg ra) false
  have atP := m p (fun _ => reach_not_table (xlate_reach h tr))
  simp only [X86.step]
  generalize X86.xlate s (s.reg ra) false = r at tr m atP ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩
  · cases tr
  · cases tr
    exact ⟨congrArg (X86.upd s.reg rd) atP, rfl, rfl, m⟩

theorem write {s : X86.MSt} {ra rs p : Nat} (h : Ready pilot .a s)
    (tr : (X86.xlate s (s.reg ra) true).1 = some p) (low : s.reg ra < X86.KBASE) :
    let u := (X86.step (.st ra rs) s).1
    Ready pilot .a u ∧ u.reg = s.reg ∧
      u.tlb = (X86.xlate s (s.reg ra) true).2.1 ∧ u.pkru = s.pkru ∧
      ∀ a, OffTables a → u.mem a = X86.upd s.mem p (s.reg rs) a := by
  refine ⟨BootCacheData.Ready.store h ra rs low, ?_⟩
  have m := frame h (s.reg ra) true
  simp only [X86.step]
  generalize X86.xlate s (s.reg ra) true = r at tr m ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩
  · cases tr
  · cases tr
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro a off
    have eq : mem a = s.mem a := m a off
    simp only [X86.upd, eq]

end FormLang.Architecture.ServicePilotTickMemory
