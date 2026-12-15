import FormLang.Architecture.ServicePilotInvokeSafety
import FormLang.Architecture.ServicePilotTickUser

namespace FormLang.Architecture.ServicePilotTickPlain
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState attempt)
open ServicePilotTickUser (Agrees)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {prev next z out y x : XSt}
    {q : Request} {b m k pc len r : Nat} {u : St} {i : XInstr}

/-- Only reads by plain instructions and the source of PUSH need this bound. -/
private def bounded : XInstr → Bool
  | .lea _ a c | .leaS _ a c | .subR a c => decide (a < 16 ∧ c < 16)
  | .movR _ a | .cmovb _ a | .test a | .push a => decide (a < 16)
  | _ => true

private theorem bounds (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030
      (ServicePilotCallWarm.post (entryState s prev q u)) pc y k)
    (dec : decodeAt (bytes y) pc = some (i,len)) : bounded i := by
  obtain ⟨p,op,_,_,hit,eq⟩ := ServicePilotInvokeData.lift_prefix call.execution.run call.decoded seg
  rw [← (Prod.mk.inj (Option.some.inj (eq.symm.trans dec))).1]
  have all : Invoke.program.all bounded := by decide +kernel
  unfold fetchX at hit
  split at hit <;> try contradiction
  have h := List.all_eq_true.mp all _ (List.mem_of_getElem? hit)
  cases op <;> exact h

theorem push_bound (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030
      (ServicePilotCallWarm.post (entryState s prev q u)) pc y k)
    (dec : decodeAt (bytes y) pc = some (.push r,len)) : r < 16 :=
  of_decide_eq_true (bounds call seg dec)

private theorem write (reg : Agrees y x) (d v : Nat) : Agrees (y.set d v) (x.set d v) := by
  refine ⟨?_, reg.cf, reg.zf, reg.df⟩
  intro j hj
  simp only [XSt.set, XSt.r, X86.upd]
  split
  · rfl
  · exact reg.regs j hj

private theorem agree (h : bounded i) (no : attempt y i = none) (reg : Agrees y x) :
    Agrees (exec1 i y) (exec1 i x) := by
  cases i <;> try contradiction
  all_goals simp only [bounded, decide_eq_true_eq] at h
  case movI d v => exact write reg d v
  case lea d a c =>
    change Agrees (y.set d (y.r a + y.r c)) (x.set d (x.r a + x.r c))
    rw [reg.regs a h.1, reg.regs c h.2]
    exact write reg _ _
  case leaS d a c =>
    rw [exec1, exec1, reg.regs a h.1, reg.regs c h.2]
    exact write reg _ _
  case movR d a =>
    rw [exec1, exec1, reg.regs a h]
    exact write reg _ _
  case zero d => exact ⟨(write reg d 0).regs, rfl, rfl, reg.df⟩
  case subR d a =>
    rw [exec1, exec1, reg.regs d h.1, reg.regs a h.2]
    exact ⟨(write reg d (wr ((y.r d : Int) - y.r a))).regs, rfl, rfl, reg.df⟩
  case cmovb d a =>
    rw [exec1, exec1, reg.cf, reg.regs a h]
    split
    · exact write reg _ _
    · exact reg
  case test a =>
    rw [exec1, exec1, reg.regs a h]
    exact ⟨reg.regs, rfl, rfl, reg.df⟩
  all_goals exact reg

theorem plain (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030
      (ServicePilotCallWarm.post (entryState s prev q u)) pc y k)
    (dec : decodeAt (bytes y) pc = some (i,len)) (no : attempt y i = none) (reg : Agrees y x) :
    Agrees (exec1 i y) (exec1 i x) ∧ attempt x i = none ∧
    (exec1 i x).m.mem = x.m.mem ∧ (exec1 i x).m.tlb = x.m.tlb ∧
    (exec1 i x).m.pkru = x.m.pkru ∧
    (BootCacheWalk.Ready pilot .a x.m → BootCacheWalk.Ready pilot .a (exec1 i x).m) := by
  refine ⟨agree (bounds call seg dec) no reg, ?_⟩
  have frame : attempt x i = none ∧ (exec1 i x).m = { x.m with reg := (exec1 i x).m.reg } := by
    cases i <;> try contradiction
    case cmovb => rw [exec1]; split <;> exact ⟨rfl,rfl⟩
    all_goals exact ⟨rfl,rfl⟩
  rw [frame.2]
  exact ⟨frame.1,rfl,rfl,rfl,fun h =>
    ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩, h.psc,
      ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩⟩

#print axioms plain
#print axioms push_bound
end FormLang.Architecture.ServicePilotTickPlain
