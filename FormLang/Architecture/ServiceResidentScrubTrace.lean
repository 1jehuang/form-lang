import FormLang.Architecture.ServicePilotTickReplay

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open Backend.X64 Sys.KService Sys.KBootPages
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState Checked attempt)
open ServicePilotTickSync (Sync)
open ServicePilotTickReplay (Segment here)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {prev next z out x y w : XSt} {b m k pc budget p n : Nat}

private theorem off {a : Nat} (ha : a < 0x101000) : ServicePilotDeliveredAD.OffTables a := by
  intro t
  cases t <;> simp only [ServicePilotDenied.TableByte, root] <;> omega

private theorem reference_step {g : XSt} {len j : Nat} {i : XInstr}
    (c : Checked q g y pc len i)
    (f : Guest.Fetch.byteNext ((pc : Int) + len) y i = some (j : Int))
    (a : Nat) (ha : a < 0x101000) : (exec1 i y).m.mem a = y.m.mem a := by
  cases i <;> try contradiction
  case push =>
    have h := c.access.physical.1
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
    (a : Nat) (ha : a < 0x101000) : w.m.mem a = y.m.mem a := by
  induction path generalizing k with
  | done => rfl
  | step lo pos hi d f _ ih =>
    have more := ServicePilotTickSuffix.append seg (.step lo pos hi d f .done)
    exact (ih more).trans (reference_step ((cl.every seg).operand d) f a ha)

theorem reference_low (cl : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (a : Nat) (ha : a < 0x101000) :
    y.m.mem a = (entryState s prev q u).m.mem a := by
  exact (along cl .done seg a ha).trans (cl.execution.run.warm.mem a (off ha .a) (by omega))

private theorem resumed_step (cl : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (sync : Sync budget y x)
    {i : XInstr} {len j : Nat}
    (dec : ServicePilotLoadedText.decodeAt (ServicePilotLiveDecode.bytes x) pc = some (i,len))
    (f : Guest.Fetch.byteNext ((pc : Int) + len) x i = some (j : Int))
    (a : Nat) (ha : a < 0x101000) : (exec1 i x).m.mem a = x.m.mem a := by
  have h := here cl seg sync
  have d := h.decode.symm.trans dec
  obtain ⟨c,eq,target⟩ := h.operand dec
  by_cases no : attempt y i = none
  · exact congrFun (ServicePilotTickPlain.plain cl seg d no sync.agrees).2.2.1 a
  have hy := (cl.every seg).timer.ready
  suffices e : ServicePilotTickEffect.Effect y x (exec1 i y) (exec1 i x) by
    rcases e.memory a (off ha) with same | changed
    · exact same.1
    · have own := changed.1
      simp only [privateByte, root] at own
      omega
  cases i <;> try contradiction
  case push =>
    exact ServicePilotTickPush.push sync.agrees hy sync.ready
      (ServicePilotTickPlain.push_bound cl seg d) (target eq)
  case pop => exact ServicePilotTickLoad.pop sync.agrees hy sync.ready sync.privateEq (target eq)
  case ld =>
    obtain ⟨_,rd⟩ := c
    exact ServicePilotTickLoad.load sync.agrees hy sync.ready sync.privateEq
      (by rw [rd.site.2]; decide) (target eq)

theorem replay_low (cl : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) (sync : Sync budget y x)
    (path : Live pc x p w n) (a : Nat) (ha : a < 0x101000) : w.m.mem a = x.m.mem a := by
  induction path generalizing k y with
  | done => rfl
  | step lo pos hi d f _ ih =>
    obtain ⟨_,_,more⟩ := ServicePilotTickReplay.every cl seg sync (.step lo pos hi d f .done)
    exact (ih more.reference more.sync).trans (resumed_step cl seg sync d f a ha)

#print axioms reference_low
#print axioms replay_low
end FormLang.Architecture.ServiceResidentWipe.Scrub
