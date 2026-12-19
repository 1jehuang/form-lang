import FormLang.Machine.Access

namespace FormLang.Machine.RecordSlots
open Proc Spine DepthGraph DepthData

theorem word_eq {i f k sz top name pc} {bp sp : Word} {m n : RAM} {j : Nat}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (ceil : Ceiling top)
    (lay : Layout top (sz name) bp sp) (own : Owner k name pc)
    (same : Same sp.toNat top m n) (need : j < locals (kind name)) :
    word n bp j = word m bp j := by
  obtain ⟨d,mem,rfl,_,a,count,ent⟩ := own
  have bounded := fit d mem
  rw [ent] at bounded
  have inside := Nat.lt_of_lt_of_le need (DepthGraph.slots h.components mem ent)
  rw [(SlotFit.enter bounded).1] at inside
  obtain ⟨dist,extent⟩ := SlotFit.slot_extent (SlotFit.limit bounded) inside
  obtain ⟨_,size,hi⟩ := lay
  have bound : bp.toNat < 2^64 := bp.toBitVec.isLt
  have addr : (bp - 8 * UInt64.ofNat (j+1)).toNat = bp.toNat - 8*(j+1) := by
    rw [UInt64.toNat_sub, dist,
      show 2^64 - 8*(j+1) + bp.toNat = bp.toNat - 8*(j+1) + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact congrArg UInt64.toNat (same.read (p := bp - 8 * UInt64.ofNat (j+1)) ceil
    (by rw [addr]; omega) (by rw [addr]; omega))

theorem event {i f k sz top name pc ret} {bp sp : Word} {m n : RAM}
    (h : Kernel.Admitted i f k) (ceil : Ceiling top) (own : Owner k name pc)
    (back : Back k sz top m bp sp ret pc) (same : Same sp.toNat top m n)
    (ev : kind name = .event) : cont n bp = cont m bp := by
  have root : ∀ {r}, Kernel.Entry k r pc → name = r := by
    rintro r ⟨s,ms,rs,ps,_⟩
    obtain ⟨d,md,rd,pd,_⟩ := own
    exact rd.symm.trans ((congrArg Site.owner (h.same ms md (pd.trans ps.symm))).trans rs)
  cases back with
  | start => rw [root h.roots.1] at ev; contradiction
  | trap => rw [root h.roots.2] at ev; contradiction
  | call _ _ lay _ _ =>
    obtain ⟨_,size,hi⟩ := lay
    exact (same.saved (bp := bp) ceil (by omega) hi).2

end FormLang.Machine.RecordSlots
