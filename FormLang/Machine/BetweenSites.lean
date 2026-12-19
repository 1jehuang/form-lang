import FormLang.Machine.TickSession

namespace FormLang.Machine.BetweenSites
open Proc Supervisor Session Spine CutPulse

private theorem interior {f : File} {v y : AtCPU} {p : Native} {env : Nat → Input}
    {j n m : Nat} (init : v.out.next = .inside p)
    (pre : PhysicalFetch.Before f (fun _ u => PhysicalFetch.intact f u.f.mem) m p.1 p.2)
    (lo : PhysicalFetch.Before f (fun ip _ => (NativeLayout.raw f).base ≤ ip) n p.1 p.2)
    (pos : 0 < n) (lt : n < m) (run : BareCPU.run f env j n v = some y) :
    y.out.events = [] ∧ y.out.bank = v.out.bank ∧ PhysicalFetch.intact f (EndToEnd.readCPU y).ram := by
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
            exact ⟨rfl,rfl,rest.1⟩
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
        exact ⟨rfl,rfl,pre.1⟩

theorem quiet {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {before : BootPages.RAM}
    {s : State Out} {t v y : AtCPU} {env : Nat → Input} {j n : Nat}
    (h : Kernel.Admitted i f k) (sizes : Sized k sz) (link : Link f k sz before s t)
    (ok : Session.Allowed f k s (env j)) (sync : Sync f k t v) (pos : 0 < n)
    (lt : n < SourceClock.width k s) (run : BareCPU.run f env j n v = some y) :
    y.out.events = [] ∧ y.out.bank = v.out.bank ∧ PhysicalFetch.intact f (EndToEnd.readCPU y).ram := by
  have rel := link.pair.next
  cases sync with
  | de =>
    have len : SourceClock.width k s = 1 := by
      unfold SourceClock.width
      cases c : s.out.next <;> rw [c] at rel <;> cases rel
    omega
  | same =>
    cases z : s.out.next <;> cases init : t.out.next <;> rw [z,init] at rel
    all_goals cases rel
    · rename_i x p agree
      obtain ⟨r,loc⟩ := agree.here
      have hit := select h loc
      simp only [SourceClock.width,z,hit] at lt
      cases r <;> simp only at lt <;> try omega
      simp only [Session.Allowed,z,Supervisor.Defined,hit] at ok
      obtain ⟨pre,lo⟩ := block h sizes link.ceiling agree loc ok.1
      exact interior init pre (lo n (Nat.le_of_lt lt)) pos lt run
    · simp [SourceClock.width,z] at lt
      omega

end FormLang.Machine.BetweenSites
