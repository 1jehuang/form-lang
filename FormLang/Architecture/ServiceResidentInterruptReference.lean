import FormLang.Architecture.ServiceResidentFence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64 Sys.KBootPages
open Sys.KService (Request)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Fence (Outside)
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState Checked)
open ServicePilotTickReplay (Segment)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {prev next z out x y w : XSt} {b m k pc budget p n : Nat}

private theorem off {a : Nat} (ha : 0x800000 ≤ a) : ServicePilotDeliveredAD.OffTables a := by
  intro t
  cases t <;> simp only [ServicePilotDenied.TableByte, root] <;> omega

private theorem reference_step {g : XSt} {len j : Nat} {i : XInstr}
    (c : Checked q g y pc len i)
    (f : Guest.Fetch.byteNext ((pc : Int) + len) y i = some (j : Int))
    (a : Nat) (ha : 0x800000 ≤ a) : (exec1 i y).m.mem a = y.m.mem a := by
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
    (seg : Segment (entryState s prev q u) pc y k) (path : Live pc y p w n)
    (a : Nat) (ha : 0x800000 ≤ a) : w.m.mem a = y.m.mem a := by
  induction path generalizing k with
  | done => rfl
  | step lo pos hi d f _ ih =>
    have more := ServicePilotTickSuffix.append seg (.step lo pos hi d f .done)
    exact (ih more).trans (reference_step ((cl.every seg).operand d) f a ha)

theorem reference {c o : XSt} (cl : SafeCall ram s c q next b u z o n)
    (seg : Segment (entryState s c q u) pc y k) : Outside (entryState s c q u) y := by
  intro a outside
  unfold reserved at outside
  by_cases low : a < 0x101000
  · exact Scrub.reference_low cl seg a low
  have high : 0x800000 ≤ a := by omega
  exact (along cl .done seg a high).trans (cl.execution.run.warm.mem a (off high .a) (by omega))

#print axioms reference
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
