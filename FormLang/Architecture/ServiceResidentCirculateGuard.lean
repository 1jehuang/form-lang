import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateOverflow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

variable {rows : List Row} {row : Row} {out : End}
open Repeat

private theorem live {st d s b} {k : Nat} (h : Mask.Trail st d k s b) (pos : 0 < k) :
    s.pc ≠ 0x1003da := by
  cases k with
  | zero => omega
  | succ k => have := h.1.lo; omega

/-- Fixed 64-bit projection only. During scrub the view retains the frozen
input memory. The cleanup prefix tracks actual scrub stores separately. -/
theorem overflow_cut {nonce : Nat} {bad b}
    (ov : Repeat.Overflow ram origin nonce s e es x bad)
    (recov : Refusal.Recovery origin bad u w io.reads io.rx io.sent b)
    (ie : Bool) (irq : Mask.Supply) {k} (le : k ≤ 20536) :
    ∃ q, Repeat.drive origin ie u w irq k (.issue io (Packet.entry x)) = some q ∧
      (∃ y, Repeat.view q = some ⟨io.reads,io.rx,io.sent,y⟩ ∧
        y.m.mem = x.m.mem ∧ Repeat.cleanup (20536-k) q) := by
  have front := packet ov.guard origin ie u w irq io
  have finish := fail_closed recov ie u w irq
  have stop : Final (.failed (.post (.scrub b (Done.last b false)))) := by
    change (Done.last b false).out ≠ none
    rw [finish.2.1]; exact nofun
  obtain ⟨q,run⟩ := Option.ne_none_iff_exists'.mp
    ((exact_time (link front (failed finish.1)) stop k).1.mpr le)
  refine ⟨q,run,?_⟩
  by_cases early : k < 2
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [← Option.some.inj run]; exact ⟨x,rfl,rfl,trivial⟩
    · obtain ⟨safe,q,step,next, _⟩ := ov.guard
      have one : Packet.Trail e.frame.owner 1 (Packet.entry x) q := ⟨safe,q,step,rfl⟩
      have ne : q.pc ≠ 0x11e77c := Nat.ne_of_lt (Nat.lt_trans next.upper (by decide))
      have path := packet one origin ie u w irq io
      rw [show branch io q = .issue io q from ite_eq_right ne] at path
      rw [Option.some.inj (run.symm.trans path)]
      exact ⟨_,rfl,one.frame.mem,trivial⟩
  by_cases fault : k < 4
  · rcases (show k = 2 ∨ k = 2+1 by omega) with rfl | rfl
    · rw [Option.some.inj (run.symm.trans front)]
      exact ⟨bad,rfl,ov.memory,trivial⟩
    · have mov := Reclaim.fire (x := bad)
        (Reclaim.at_11e77c (Reclaim.attached ov.armed.code)) (by decide) trivial
      obtain ⟨safe,q,step,_⟩ := recov.edge
      have one : Reclaim.Trail 1 ⟨0x11e77c,bad⟩ q := ⟨safe,q,step,rfl⟩
      have eq := Option.some.inj (one.run.symm.trans mov.run)
      rw [eq] at one
      have path := link front (failed (Refusal.back one origin ie u w irq io.reads io.rx io.sent))
      rw [Option.some.inj (run.symm.trans path)]
      exact ⟨_,rfl,ov.memory,trivial⟩
  by_cases ret : k < 13
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    obtain ⟨a,p,suffix,r,x,o,go⟩ := recov.return_at ie j (by omega)
    have ne := live suffix (by omega)
    simp only [Done.hand,ite_eq_right ne] at go
    rw [show 4+j = 2+(2+j) from Nat.add_assoc 2 2 j] at run
    have path := link front (failed (go u w irq))
    rw [Option.some.inj (run.symm.trans path)]
    refine ⟨machine a,?_,(Refusal.return_mem ov.armed.code p (by omega)).trans ov.memory,trivial⟩
    simp only [view,Refusal.view,r,x,o]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ k by omega)
  obtain ⟨z,ran,cut⟩ := recov.wipe_at ie irq j (by omega)
  rw [show 13+j = 2+(11+j) from Nat.add_assoc 2 11 j] at run
  rw [Option.some.inj (run.symm.trans (link front (failed ran)))]
  refine ⟨machine b,?_,recov.mem.trans ov.memory,⟨j,by omega,cut⟩⟩
  simp only [view,Refusal.view,recov.reads,recov.rx,recov.sent]

#print axioms overflow_cut
end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
