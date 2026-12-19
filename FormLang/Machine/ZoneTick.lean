import FormLang.Machine.ZoneBlock
import FormLang.Machine.ZoneFetch
import FormLang.Machine.ZoneInterior
import FormLang.Machine.ZoneCut

namespace FormLang.Machine.ZoneTick
open Proc Supervisor Session Spine StackZone LocalRank EndToEnd SourceClock CutPulse

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {before : BootPages.RAM}
  {s : State Out} {t v y : AtCPU} {w : World} {j n : Nat}

private theorem boundary (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (link : Link f k sz before s t) (old : Held k s) (sync : Sync f k t v) : Bounded v := by
  intro p hit
  cases sync with
  | de => contradiction
  | same =>
    have rel := link.pair.next
    rw [hit] at rel
    cases z : s.out.next <;> rw [z] at rel <;> cases rel
    rename_i x agree
    obtain ⟨r,loc⟩ := agree.here
    rw [agree.agree.2.1]
    exact (ZoneCut.bound h sizes link.ceiling loc (old x z r (select h loc))).1

private theorem interior {env : Nat → Input}
    (h : Kernel.Admitted i f k) (sizes : Sized k sz) (link : Link f k sz before s t)
    (old : Held k s) (ok : Session.Allowed f k s (env j)) (sync : Sync f k t v)
    (pos : 0 < n) (lt : n < width k s) (run : BareCPU.run f env j n v = some y) :
    Bounded y := by
  have rel := link.pair.next
  cases sync with
  | de =>
    have len : width k s = 1 := by
      unfold width
      cases c : s.out.next <;> rw [c] at rel <;> cases rel
    omega
  | same =>
    cases z : s.out.next <;> cases init : t.out.next <;> rw [z,init] at rel
    all_goals cases rel
    · rename_i x p agree
      obtain ⟨r,loc⟩ := agree.here
      have hit := select h loc
      have budget := ZoneCut.bound h sizes link.ceiling loc (old x z r hit)
      simp only [width,z,hit] at lt
      cases r <;> simp only at lt <;> try omega
      rename_i d
      simp only [Session.Allowed,z,Supervisor.Defined,hit] at ok
      obtain ⟨pre,lo⟩ := block h sizes link.ceiling agree loc ok.1
      refine ZoneInterior.inside init ?_ (lo n (Nat.le_of_lt lt)) pos lt run
      have pc : p.1 = d.pc := agree.agree.1.trans loc.pc
      rw [pc] at pre ⊢
      have room := budget.2 d rfl
      have valid := budget.1
      rw [← agree.agree.2.1] at valid room
      exact ZoneFetch.seen (d := d) (valid_of_chain h.translated loc.valid) pre
        (ZoneBlock.lower_ok valid room)
    · simp [width,z] at lt
      omega

/-- At every modeled tick, not just at calls, the live RSP lies between
    the bottom of the charged window and the top of the reset stack. -/
theorem bounded (file : Kernel.admit i f = .ok k)
    (defined : EndToEnd.Defined f k (sampled f k w) n)
    (old : ∀ r ≤ n, Held k (spec f k (sampled f k w) r)) (limit : j ≤ time f k w n) :
    ∃ t, BareCPU.execute f w j = some t ∧ Bounded t := by
  have h := Kernel.admitted file
  obtain ⟨sz,sizes⟩ := SlotFit.valid h.slots
  obtain ⟨r,lo,hi⟩ := between f k w j
  have le : r ≤ n := Nat.le_of_not_lt fun gt =>
    Nat.not_le_of_lt (strict f k w gt) (Nat.le_trans lo limit)
  obtain ⟨a,b,link,sync,e⟩ := Clocked.linked (w := w) (n := r) h sizes
    fun p hp => defined p (by omega)
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst j
    exact ⟨_,e,boundary h sizes link (old r le) sync⟩
  · have right : r < n := Nat.lt_of_le_of_ne le (by intro eq; subst n; omega)
    obtain ⟨c,atC⟩ := Clocked.earlier (Clocked.at_cut file defined).choose_spec.1 limit
    let δ := j - time f k w r
    have small : δ < width k (spec f k (sampled f k w) r) := by
      rw [SourceClock.next] at hi; unfold δ; omega
    have more : BareCPU.run f w.input (time f k w r) δ b = some c := by
      rw [← BareCPU.extend e,Nat.add_sub_of_le lo]; exact atC
    exact ⟨c,atC,interior (env := w.input) (j := time f k w r) h sizes link
      (old r le) (defined r right) sync (Nat.sub_pos_of_lt lt) small more⟩

end FormLang.Machine.ZoneTick
