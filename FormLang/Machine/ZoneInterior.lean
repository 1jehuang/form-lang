import FormLang.Machine.StackZone

namespace FormLang.Machine.ZoneInterior
open Proc StackZone Supervisor Session CutPulse

theorem inside {f : File} {v y : AtCPU} {p : Native} {env : Nat → Input}
    {j n m : Nat} (init : v.out.next = .inside p)
    (pre : PhysicalFetch.Before f (fun _ u => In u.f) m p.1 p.2)
    (lo : PhysicalFetch.Before f (fun ip _ => (NativeLayout.raw f).base ≤ ip) n p.1 p.2)
    (pos : 0 < n) (lt : n < m) (run : BareCPU.run f env j n v = some y) :
    Bounded y := by
  induction n generalizing j v p m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [PhysicalFetch.Before] at pre lo
      cases e : PhysicalFetch.step f p.1 p.2 with
      | some q =>
        have first : BareCPU.step f (env j) v = some (TickDrive.running v q) := by
          simp [BareCPU.step,init,BareCPU.call,lo.1,BareCPU.ordinary,e,TickDrive.running]
        rw [BareCPU.run,first,Option.bind_some] at run
        have rest := pre.2 q.1 q.2 e
        cases n with
        | zero =>
          rw [BareCPU.run,Option.some.injEq] at run
          subst y
          cases m with
          | zero => omega
          | succ m =>
            rw [PhysicalFetch.Before] at rest
            intro r hr
            cases hr
            exact rest.1
        | succ n => exact ih (v := TickDrive.running v q) (j := j+1) (p := q) rfl rest (lo.2 _ _ e) (by omega) (by omega) run
      | none =>
        have hit : ∃ a, (PhysicalFetch.view f p.2.f.mem).fetch p.1 = some (.plain .div,a) := by
          rw [BareCPU.run] at run
          simp only [BareCPU.step,init,BareCPU.call,ite_eq_left lo.1,BareCPU.ordinary,e] at run
          split at run
          · exact ⟨_,by assumption⟩
          · contradiction
        obtain ⟨a,op⟩ := hit
        rw [TickDrive.trap init lo.1 op e pos,Option.some.injEq] at run
        subst y
        intro r hr
        cases hr

end FormLang.Machine.ZoneInterior
