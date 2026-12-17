import FormLang.Architecture.ServiceResidentWeaveState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

open ServicePilotInvokeSafety (Checked)
open ServicePilotTickReplay (Segment)
private theorem reference_step {g : XSt} {len j : Nat} {i : XInstr}
    (c : Checked q g y pc len i)
    (f : Guest.Fetch.byteNext ((pc : Int) + len) y i = some (j : Int))
    (a : Nat) (ha : 0x11b020 ≤ a) : (exec1 i y).m.mem a = y.m.mem a := by
  cases i <;> try contradiction
  case push =>
    have h := c.access.physical.2
    rw [c.write, X86.upd, ite_eq_right (by omega)]
  case pop => exact congrFun c.unchanged a
  case ld =>
    obtain ⟨_,rd⟩ := c
    have tr := rd.translation
    unfold XSt.r at tr
    simp only [exec1, x86, X86.step, tr]
  all_goals exact congrFun c.2 a

private theorem along (cl : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (path : ServicePilotLiveDecode.Trace pc y p w n)
    (a : Nat) (ha : 0x11b020 ≤ a) : w.m.mem a = y.m.mem a := by
  induction path generalizing k with
  | done => rfl
  | step lo pos hi d f _ ih =>
    have more := ServicePilotTickSuffix.append seg (.step lo pos hi d f .done)
    exact (ih more).trans (reference_step ((cl.every seg).operand d) f a ha)

private theorem staged (cl : SafeCall ram s c q next b u z o n)
    (seg : Segment (entryState s c q u) pc y k) (p : Nat) (lo : 0x11b020 ≤ p) :
    y.m.mem p = (ServicePilotRecurring.input c q s.layout).m.mem p := by
  obtain ⟨_, _, rest⟩ := ServicePilotTickSuffix.remainder cl seg
  have start := cl.execution.start
  exact (along cl seg rest p lo).symm.trans ((cl.execution.run.preserved p (by omega)).trans
    ((start.prepared.controller p (by omega)).trans (start.saved.controller p lo)))

theorem Live.upper (l : Live cl a) (p : Nat) (lo : 0x11b020 ≤ p) (hi : p < 0x800000) :
    a.cpu.m.mem p = (ServicePilotRecurring.input c q s.layout).m.mem p := by
  obtain ⟨h, m, pre, rfl⟩ := l.witness
  refine (Burst.inside m h.cpu.m.mem (a := p) ⟨by omega, hi⟩).trans ?_
  cases pre.1 with
  | first _ _ seg => exact staged cl seg p lo
  | afterTick point =>
    exact (point.matched.sync.controller p (by omega)).trans
      (staged cl point.matched.reference p lo)

#print axioms Live.upper
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
