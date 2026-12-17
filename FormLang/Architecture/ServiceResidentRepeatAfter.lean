import FormLang.Architecture.ServiceResidentRepeatBoundary
import FormLang.Architecture.ServiceResidentRepeatFaultView
import FormLang.Architecture.ServiceResidentRepeatProtected
import FormLang.Architecture.ServiceResidentRepeatFlag
import FormLang.Architecture.ServiceResidentRepeatIssueCut
import FormLang.Architecture.ServiceResidentRepeatStable

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
theorem Leg.slice {ram origin h i count bank s u w b j y v f o} (a : Leg ram origin h i count bank s u w b j y v f o) {ie : Bool} {irq : Mask.Supply} {k q}
    (run : drive origin ie u w irq k (enter v) = some q) :
    ∃ z, Slice v o.entry.frame.owner (o.span-k) q z := by
  by_cases past : k < o.scan
  · exact a.before ie irq run past
  obtain ⟨path,stop⟩ := a.execute ie u w irq
  have le := (exact_time path stop k).1.mp (by rw [run]; exact nofun)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt past)
  have small : l ≤ o.ticks := Nat.le_of_add_le_add_left le
  have endAt : drive origin ie u w irq l (.issue (channels v) (Packet.entry o.sel)) = some q := by
    rw [drive_add,Visit.scan,locate a.loaded a.pick] at run
    exact run
  rw [Visit.span,Nat.add_sub_add_left]
  by_cases full : count = 2^64-1
  · obtain ⟨z,seen,mem,wipe⟩ := a.decision.refusal full ie irq endAt small
    refine ⟨z,seen,?_,wipe⟩
    intro p off gp away
    rw [mem]
    exact a.keep p off gp away
  have room : count < 2^64-1 := by
    have ok : count < 2^64-1 ∨ count = 2^64-1 := by
      have d := a.decision
      generalize o.ticks = n, o.finish = t at d
      cases d with
      | ready _ lt => exact .inl lt
      | exhausted _ h => exact .inr h
    exact ok.resolve_right full
  obtain ⟨s,atCut,_,mem⟩ := a.issue_cut room ie u w irq l small
  cases Option.some.inj (endAt.symm.trans atCut)
  exact ⟨s.cpu,rfl,fun p off gp away => (mem p away).trans (a.keep p off gp away),trivial⟩

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

theorem Handoff.after (p : Handoff (h := h) r u w irq m v o)
    (run : drive origin ie u w irq j (enter v) = some ph) :
    ∃ q, Cut (h := h) r ie u w irq (m+j) (o.span-j) ph q (some o.entry.frame.owner) := by
  have first := p.boundary ie
  have pc : v.pc = 0x11ec40 := (p.call.execute ie).2
  obtain ⟨_,_,_,_,_,_,_,leg⟩ := p
  obtain ⟨z,cut⟩ := leg.slice run
  have owner : o.entry.frame.owner < 16 := by
    rw [←leg.index,leg.next]
    exact Nat.mod_lt _ (by decide)
  refine ⟨⟨v.reads,v.rx,v.sent,z⟩, cut.seen, first.status, first.rx, first.sent,
    cut.memory.stage owner first.clean, ?_, ?_, cut.wipe, ?_⟩
  · intro q lo ne
    exact (cut.memory.account lo (fun eq => ne (congrArg some eq))).trans (first.held q lo)
  · intro q outside off priv gp all
    exact (cut.memory q priv gp (all _ rfl)).trans (first.exterior q outside off priv gp)
  · intro st d g rd rx supply
    have old := prior (first.replay st d g rd rx supply)
    rw [show latch (.read (.active v)) = enter v from ite_eq_left pc] at old
    exact link old (leg.stable ie irq run st d g).1

#print axioms Leg.slice
#print axioms Handoff.after

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
