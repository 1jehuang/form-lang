import FormLang.Architecture.ServiceResidentRestartDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

theorem Visit.run_iff {b : Visit} {a z} : b.run a = some z ↔
    ∃ h m u n, start? b.header b.initial = some (h,m) ∧ m.lookup b.slot = some a ∧
      Approved h h.start m b.turns u n ∧ z = view n b.slot := by
  constructor
  · intro ok
    obtain ⟨⟨h,m⟩, start, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i eq
    obtain ⟨⟨u,n⟩, checked, result⟩ := Option.bind_eq_some_iff.mp ok
    have approved := check_iff.mp checked
    exact ⟨h,m,u,n,start, (same_iff _ _ |>.mp eq) ▸ found, approved,
      Option.some.inj (result.symm.trans (domain approved b.slot ⟨s,found⟩))⟩
  · rintro ⟨h,m,u,n,start,found,approved,rfl⟩
    simp [Visit.run, start, found, same_iff, check_iff.mpr approved,
      domain approved b.slot ⟨a,found⟩]

theorem Visit.fixed {b : Visit} {a z t w} (x : b.run a = some z) (y : b.run t = some w) :
    a = t ∧ z = w := by
  obtain ⟨_,_,_,_,sx,ax,_⟩ := run_iff.mp x
  obtain ⟨_,_,_,_,sy,ay,_⟩ := run_iff.mp y
  cases Option.some.inj (sx.symm.trans sy)
  have eq := Option.some.inj (ax.symm.trans ay)
  subst t
  exact ⟨rfl, Option.some.inj (x.symm.trans y)⟩

theorem Visit.missing {b : Visit} {a h m} (start : start? b.header b.initial = some (h,m))
    (bad : b.slot ∉ Sys.KResident.owners h.enabled) : b.run a = none := by
  cases ok : b.run a with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,_,sx,found,_⟩ := run_iff.mp ok
    cases Option.some.inj (start.symm.trans sx)
    apply False.elim
    apply bad
    rw [← (decode_iff.mp (start_iff.mp start).2.2.1).1]
    obtain ⟨p,mem,key⟩ := List.lookup_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨a,found⟩)
    exact List.mem_map.mpr ⟨p,mem,(beq_iff_eq.mp key).symm⟩

#print axioms Visit.run_iff
#print axioms Visit.fixed
#print axioms Visit.missing
end FormLang.Architecture.ServiceResident.Grant.Restart
