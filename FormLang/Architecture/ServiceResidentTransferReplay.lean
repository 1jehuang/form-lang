import FormLang.Architecture.ServiceResidentTransferPath
import FormLang.Architecture.ServiceResidentTransferDrive
import FormLang.Architecture.ServiceResidentTransferFrame
import FormLang.Architecture.ServiceResidentTransferSlot
import FormLang.Architecture.ServiceResidentPacketKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
variable {i n p t : Nat} {q : Request} {x y : XSt}

/-- For nonterminal cuts this is a property of the actual fetch, not a
precondition on the runner. Even the byte spill and CALL use reached RAM. -/
def Allowed (i : Nat) (q : Request) (s : S) : Prop :=
  ∃ op fall, fetch s.cpu.m.mem s.pc = some (op,fall) ∧ Permit i q s.cpu op

private theorem outside {a : Nat} (lo : 0x11e000 ≤ a) : ¬ Write q a := by
  intro w
  have frame := store w
  omega

theorem Path.code (a : Path i q p x t y n) (text : Code x.m.mem) : Code y.m.mem :=
  text.keep fun b lo _ => a.keep b (outside lo)

theorem Path.allowed (a : Path i q p x t y n) (text : Code x.m.mem) (pos : 0 < n) :
    Allowed i q ⟨p,x⟩ := by
  cases a with
  | done => omega
  | step f _ permit _ => exact ⟨_,_,(fetch_eq text p).trans f,permit⟩

/-- Replay the same certified path with either the isolated fragment or
the whole driver. A store cannot change a later instruction byte. -/
theorem Path.replay (a : Path i q p x t y n) (text : Code x.m.mem) :
    run n ⟨p,x⟩ = some ⟨t,y⟩ ∧ drive n ⟨p,x⟩ = some ⟨t,y⟩ := by
  induction a with
  | done => exact ⟨rfl,rfl⟩
  | @step p x op fall p' endPC y n f eq permit _ ih =>
    have live := (fetch_eq text p).trans f
    have loc := location live
    have ok : ¬ exit p := by unfold exit; omega
    have frame : Code (op.exec x fall).m.mem :=
      text.keep fun b lo _ => Transfer.keep permit b (outside lo)
    have next : Transfer.step ⟨p,x⟩ = some ⟨p',op.exec x fall⟩ := by
      rw [← eq]
      simp only [Transfer.step, live]; rfl
    have go : advance ⟨p,x⟩ = some ⟨p',op.exec x fall⟩ := by
      unfold advance
      rw [ite_eq_right ok, ite_eq_left loc]
      exact next
    rw [run,next,drive,go]
    exact ih frame

#print axioms Path.code
#print axioms Path.allowed
#print axioms Path.replay

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
