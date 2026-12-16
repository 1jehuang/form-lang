import FormLang.Architecture.ServiceResidentMaskFates

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {s t : S} {x : XSt} {n : Nat}

theorem unique {m : Nat} {u : S} (a : Clock st d f s n t) (b : Clock st d f s m u) :
    n = m ∧ t = u := by
  have eq := (b.first n).mp ⟨t, a.path.run, a.done⟩
  subst m
  exact ⟨rfl, Option.some.inj (a.path.run.symm.trans b.path.run)⟩

private theorem noClock (h : ∀ k, follow st d f k s ≠ none →
    ∃ v, Path st d f k s v ∧ v.rx = s.rx ∧ ¬exit v.pc) :
    ¬Refused x st d f s ∧ ¬Allowed st d f s := by
  have no {k : Nat} {u : S} (c : Clock st d f s k u) : False := by
    obtain ⟨v, p, _, out⟩ := h k ((c.cost k).mpr (Nat.le_refl k))
    have eq := Option.some.inj (p.run.symm.trans c.path.run)
    subst v
    exact out c.done
  constructor
  · rintro ⟨_, _, c, _⟩
    exact no c
  · rintro ⟨_, _, _, _, _, _, _, _, c, _⟩
    exact no c

theorem apart (x : XSt) (s : S) (st d : Status) (f : Supply) :
    let a := Forever st d f s
    let b := ∃ n t, Stuck st d f s n t
    let c := Refused x st d f s
    let e := Allowed st d f s
    (a → ¬ b ∧ ¬ c ∧ ¬ e) ∧ (b → ¬ c ∧ ¬ e) ∧ (c → ¬ e) := by
  refine ⟨fun a => ⟨?_, noClock (fun k _ => a.every k)⟩, ?_, ?_⟩
  · rintro ⟨n, _, h⟩
    obtain ⟨v, p, _⟩ := a.every (n+1)
    exact Nat.not_succ_le_self n ((h.cost (n+1)).mp (by rw [p.run]; simp))
  · rintro ⟨_, _, h⟩
    exact noClock (fun k run => h.cuts k ((h.cost k).mp run))
  · rintro ⟨_, t, r, ret, _⟩ ⟨_, _, u, _, _, _, _, _, c, sel, _⟩
    have eq := (unique r c).2
    subst u
    have pc := ret.pc.symm.trans sel.pc
    unfold acceptPC at pc
    split at pc <;> contradiction

#print axioms unique
#print axioms apart

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
