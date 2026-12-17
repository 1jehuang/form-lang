import FormLang.Architecture.ServiceResidentNotifyReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
private theorem quiet {st d n s t} (p : Mask.Trail st d n s t) (u w : Status)
    (reads : t.reads = s.reads) (rx : t.rx = s.rx) : Mask.Trail u w n s t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    obtain ⟨ok,y,h,rest⟩ := p
    have one : Mask.Trail st d 1 s y := ⟨ok,y,h,rfl⟩
    obtain ⟨a,b,_,replay⟩ := Mask.run_effect one.run
    obtain ⟨c,e,_⟩ := Mask.run_effect (Mask.Trail.run rest)
    have same := replay u w (by intros; omega) (by intros; omega)
    refine ⟨ok,y,?_,ih rest (by omega) (by omega)⟩
    rw [Mask.run] at same
    cases hs : Mask.step u w s <;> rw [hs] at same
    · contradiction
    · exact same

theorem Recovery.again {origin st d s v} (a : Recovery origin st d s v) (u w : Status) :
    Recovery origin u w s v :=
  { a with body := quiet a.body u w a.reads a.rx }

private def Framed (st d : Status) (n : Nat) (s : S) : Prop :=
  ∀ k t, k ≤ n → Mask.run st d k s = some t → t.base.m.mem = s.base.m.mem

private theorem site {st d n pc w op} {s : S}
    (fetch : Mask.fetch s.base.m.mem pc = some (op,w)) (here : s.pc = pc)
    (bounds : 0x11e428 ≤ pc ∧ pc < 0x11e4c0) (port : Mask.port s op = true)
    (mem : (Mask.act st d op w s).base.m.mem = s.base.m.mem)
    (rest : Framed st d n (Mask.act st d op w s)) : Framed st d (n+1) s := by
  intro k t le path
  cases k with
  | zero => rw [← Option.some.inj (show some s = some t from path)]
  | succ k =>
    have step : Mask.step st d s = some (Mask.act st d op w s) := by
      unfold Mask.step
      have go : ¬Mask.stopped pc := by unfold Mask.stopped; omega
      rw [here, ite_eq_right go, fetch]
      change (if Mask.port s op then some (Mask.act st d op w s) else none) = _
      exact ite_eq_left port
    rw [Mask.run, step] at path
    exact (rest k t (Nat.le_of_succ_le_succ le) path).trans mem

private theorem frame {st d : Status} {s : S} (text : Mask.Text s.base.m.mem)
    (pc : s.pc = 0x11e450) : Framed st d 9 s := by
  have eq : s = {s with pc := 0x11e450} := by rw [← pc]
  rw [eq]
  refine site (s := {s with pc := 0x11e450}) (Mask.at_11e450 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e455 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e45a text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e45c text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e461 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e466 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e46b text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e473 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e47a text) rfl (by decide) rfl rfl ?_
  intro j v bound path
  obtain rfl := Nat.eq_zero_of_le_zero bound
  rw [← Option.some.inj (show some _ = some v from path)]

theorem Recovery.return_mem {origin st d s v} (a : Recovery origin st d s v)
    {k t} (le : k ≤ 9) (path : Mask.run st d k s = some t) :
    t.base.m.mem = s.base.m.mem :=
  frame a.text a.pc k t le path

#print axioms Recovery.again
#print axioms Recovery.return_mem

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
