import FormLang.Architecture.ServicePilotInvokeSafety

/-! B's incoming slot survives staging, the shim CALL and every live Invoke prefix. -/
namespace FormLang.Architecture.ServicePilotTickOperand
open Backend.X64 Sys.KService
open ServicePilotInvokeSafety (SafeCall entryState Checked)

variable {ram : BootByteWalk.Bytes} {s : ServicePilotHistory.Setup} {prev next z out y : XSt}
  {q : Request} {u : Sys.X86Trap.St} {b m pc k : Nat}

private theorem frame {b : ByteArray} {x : XSt} {r : ServicePilotFrame.Request} (small : r.count ≤ 256) :
    (ServicePilotFrameMachine.user b x r u).m.mem 0x113000 = x.m.mem 0x113000 := by
  have view (a : Nat) (h : ¬ ServicePilotKeptMasked.Masked a) :
      (ServicePilotFrameMachine.user b x r u).m.mem a = (ServicePilotFrame.build x r).m.mem a :=
    ServicePilotIretReady.view_off h
  exact (view 0x113000 (by decide)).trans (ServicePilotRecordLink.build_frame x r small _ (by decide))

private theorem warm (h : SafeCall ram s prev q next b u z out m) :
    (ServicePilotCallWarm.post (entryState s prev q u)).m.mem 0x113000 = prev.m.mem 0x113000 := by
  have e := h.execution.start
  have small := Nat.le_trans (Nat.le_of_eq (e.prepared.len.symm.trans e.entry.len)) e.entry.small
  have placed := ServicePilotLoadedRequest.placed prev q _ _ s.layout.ret s.layout.dev
    e.entry.small s.layout.hi
  have lo := s.layout.lo
  refine (h.execution.run.warm.mem _ (by unfold ServicePilotDenied.TableByte; decide) (by decide)).trans ?_
  exact (frame (b := ServicePilotWitnessElf.pilot)
    (x := ServicePilotCallerFrame.before (ServicePilotRecurring.input prev q s.layout))
    (u := u) small).trans ((e.saved.below _ (by decide) (by decide) (by decide)).trans
      (placed.below _ (by omega)))

private theorem operand {g : XSt} {len : Nat} {i : XInstr} (c : Checked q g y pc len i) :
    (exec1 i y).m.mem 0x113000 = y.m.mem 0x113000 := by
  cases i <;> try contradiction
  case ld =>
    obtain ⟨_,r⟩ := c
    have xl := r.translation
    unfold XSt.r at xl
    simp only [exec1, x86, X86.step, xl]
  case push =>
    have hi := c.access.physical.2
    rw [c.write, X86.upd, ite_eq_right (by omega)]
  case pop => rw [c.unchanged]
  case ret => rfl
  all_goals exact congrFun c.2 _

private theorem extend {p j n : Nat} {x w : XSt} (pre : ServicePilotLiveDecode.Trace p x pc y n)
    (one : ServicePilotLiveDecode.Trace pc y j w 1) : ServicePilotLiveDecode.Trace p x j w (n+1) := by
  induction pre with
  | done => exact one
  | step lo pos hi d a _ ih => exact .step lo pos hi d a (ih one)

theorem peer (h : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (ServicePilotCallWarm.post (entryState s prev q u)) pc y k) :
    y.m.mem 0x113000 = prev.m.mem 0x113000 := by
  suffices keep : ∀ {p x n}, ServicePilotLiveDecode.Trace 0x200030 (ServicePilotCallWarm.post (entryState s prev q u)) p x n →
      ServicePilotLiveDecode.Trace p x pc y k → y.m.mem 0x113000 = x.m.mem 0x113000 from
    (keep .done seg).trans (warm h)
  clear seg
  induction k with
  | zero => intro p x n pre tail; cases tail; rfl
  | succ k ih =>
    intro p x n pre tail
    cases tail with
    | step lo pos hi d a rest =>
      exact (ih (extend pre (.step lo pos hi d a .done)) rest).trans
        (operand ((h.every pre).operand d))

#print axioms peer
end FormLang.Architecture.ServicePilotTickOperand
