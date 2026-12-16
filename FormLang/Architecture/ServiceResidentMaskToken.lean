import FormLang.Architecture.ServiceResidentMaskDead
import FormLang.Architecture.ServiceResidentFabricPaid
import FormLang.Architecture.ServiceResidentFabricCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

section
open Enroll

private theorem act_token {s : S} {op : Enroll.Op} (h : Permit s op) (st d : Status) (k : Nat) :
    (Enroll.act st d op k s).base.m.mem 0x109000 = s.base.m.mem 0x109000 := by
  cases op with
  | storeDi | store8 | store11 =>
    simp only [Permit] at h
    apply ServiceResidentPacked.store_frame
    unfold cell
    omega
  | saveBP | save13 | save14 | save3 | save12 | save15 =>
    simp only [Permit] at h
    simp only [Enroll.act, Enroll.save, XSt.setM, X86.upd, h]
    apply ite_eq_right
    omega
  | je | jne | jae | input => simp only [Enroll.act]; split <;> rfl
  | _ => rfl

private theorem step_token {s t st d} (a : Access s) (r : Enroll.step st d s = some t) :
    t.base.m.mem 0x109000 = s.base.m.mem 0x109000 := by
  unfold Enroll.step at r
  split at r
  · contradiction
  cases e : Enroll.fetch s.base.m.mem s.pc with
  | none => rw [e] at r; contradiction
  | some pair =>
    obtain ⟨op,k⟩ := pair
    rw [e] at r
    change (if Enroll.port s op then some (Enroll.act st d op k s) else none) = some t at r
    split at r
    · cases r
      exact act_token (a.data e) st d k
    · contradiction

private def Token (v : Enroll.State) := ∀ s, v = .header s → s.base.m.mem 0x109000 = 0

private theorem enter_token {ram cpu plan x ie st d v} (boot : Startup.Run ram cpu plan x)
    (h : Nonce.Reached x ie st d v) : Token (Enroll.enter v) := by
  intro s eq
  have keep := h.keeps boot
  cases h with
  | @intake p u set t =>
    rw [Enroll.enter] at eq
    split at eq
    · cases eq
      change u.base.m.mem 0x109000 = 0
      rw [t.memory]
      refine (Nonce.outside _ ?_ _ (by decide)).trans ((keep _ ?_).trans (dead boot))
      · rw [ServiceResident.Raw.window_length]
        have := t.bound
        unfold Nonce.committed
        split <;> omega
      · unfold Prime.Allowed Scheduler.GP; decide
    · contradiction
  | _ => contradiction

private theorem next_token {ram cpu plan x ie st d v u} (boot : Startup.Run ram cpu plan x)
    (a : Fabric.Reached x ie st d v) (z : Token v) (r : Enroll.stepAt x ie st d v = some u) :
    Token u := by
  cases a with
  | @prior n v path _ =>
    rw [Enroll.stepAt] at r
    obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp r
    refine enter_token boot (Nonce.reached (ie := ie) (st := st) (d := d) (n := n+1) boot ?_)
    unfold Nonce.launch at path ⊢
    rw [Nonce.runAt_add,path]
    change Nonce.runAt x ie st d 1 v = some w
    rw [Nonce.runAt,h]
    rfl
  | header _ _ p =>
    rw [Enroll.stepAt] at r
    obtain ⟨t,one,rfl⟩ := Option.map_eq_some_iff.mp r
    intro s eq
    unfold Enroll.hand at eq
    split at eq
    · contradiction
    · cases eq; exact (step_token (p.next one).1 one).trans (z _ rfl)
  | refusal _ _ =>
    rw [Enroll.stepAt] at r
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp r
    intro s eq; contradiction

private theorem launch_token {ram cpu plan x ie st d n v} (boot : Startup.Run ram cpu plan x)
    (path : Enroll.launch x ie st d n = some v) : Token v := by
  suffices ∀ u, Fabric.Reached x ie st d u → Token u → Enroll.runAt x ie st d n u = some v → Token v from
    this _ (.prior (n := 0) rfl (.setup (n := 0) rfl)) (by intro s eq; contradiction) path
  clear path
  induction n with
  | zero =>
    intro u _ z r
    rw [Enroll.runAt, Option.some.injEq] at r
    exact r ▸ z
  | succ n ih =>
    intro u a z r
    rw [Enroll.runAt] at r
    cases e : Enroll.stepAt x ie st d u with
    | none => rw [e] at r; contradiction
    | some t =>
      rw [e] at r
      exact ih t (a.next boot e) (next_token boot a z e) r
end

/-- The full token word remains clear at every header cut of the resident projection. -/
theorem inactive {ram cpu plan x ie st d q s rs} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs)) : s.base.m.mem 0x109000 = 0 := by
  obtain ⟨v,c⟩ := Enroll.Fabric.cut boot r
  have eq := c.state
  cases v with
  | header t =>
    cases eq
    change Nonce.Shared.fill (Nonce.Shared.traffic x q).1 t.base.m.mem 0x109000 = 0
    rw [Nonce.Shared.fill, ite_eq_left (Or.inl (show ServiceResidentBus.Safe 0x109000 by decide))]
    exact launch_token boot c.path t rfl
  | _ => contradiction

#print axioms inactive
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
