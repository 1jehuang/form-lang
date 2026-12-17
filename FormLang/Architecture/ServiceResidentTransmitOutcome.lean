import FormLang.Architecture.ServiceResidentTransmitChain
import FormLang.Architecture.ServiceResidentTransmitBounds
import FormLang.Architecture.ServiceResidentTransmitCuts
import FormLang.Architecture.ServiceResidentTransmitClean
import FormLang.Architecture.ServiceResidentTransmitCausal
import FormLang.Architecture.ServiceResidentTransmitImmediate
import FormLang.Architecture.ServiceResidentAbortWalk

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- One complete attempt, stopping immediately before the first ACK setup
instruction or before the shared failure epilogue. All cursors are absolute. -/
structure Outcome (v : XSt) (st : Status) (i : Nat) (out : List UInt8)
    (j : Nat) (ok : Bool) (ops : List Traffic.Op) (t : S) : Prop where
  walk : Traffic.Walk st i (Traffic.send (Answer.record v)) j ok ops
  path : Trail st (bill st i j ok ops.length) (initial v i out) t
  pc : t.pc = if ok then 0x11ea31 else 0x11e77c
  reads : t.reads = j
  wire : t.sent = out ++ (Answer.record v).take ops.length

variable {v : XSt} {st : Status} {i j : Nat} {ok : Bool} {ops : List Traffic.Op}
  {out : List UInt8} {t : S}

private theorem payload (p : Traffic.Walk st i (Traffic.send (Answer.record v)) j ok ops) :
    ops.map Traffic.Op.byte = (Answer.record v).take ops.length := by
  conv => lhs; rw [(sent p).1]
  simp [Traffic.send,List.map_map,Function.comp_def,Traffic.Op.byte]

theorem execute (code : Code v.m.mem) (small : v.r 5 < 16) (ports : Ports v)
    (p : Traffic.Walk st i (Traffic.send (Answer.record v)) j ok ops) (out : List UInt8) :
    ∃ t, Outcome v st i out j ok ops t := by
  let c := (initial v i out).toCore
  have ready : Ready v c := ⟨rfl,rfl,attached code,ports,small⟩
  obtain ⟨b,all,d⟩ := linked.send ready (show Args v c 0x11e848 from And.intro rfl rfl) p
  obtain ⟨ax,dx,z,path⟩ := all (v.r 0) (v.r 2) v.zf
  exact ⟨_,p,path,rfl,rfl,d.sent.trans (congrArg (out ++ ·) (payload p))⟩

theorem total (code : Code v.m.mem) (small : v.r 5 < 16) (ports : Ports v)
    (st : Status) (i : Nat) (out : List UInt8) :
    ∃ j ok ops t, Outcome v st i out j ok ops t := by
  obtain ⟨j,ok,ops,p,_⟩ := ServiceResident.Abort.finite st i _ (Traffic.send_fixed (Answer.record v))
  exact ⟨j,ok,ops,execute code small ports p out⟩

theorem Outcome.exited (a : Outcome v st i out j ok ops t) : exit t.pc := by
  rw [a.pc]; cases ok <;> decide

theorem Outcome.first (a : Outcome v st i out j ok ops t) (k : Nat) :
    (run st k (initial v i out) ≠ none ↔ k ≤ bill st i j ok ops.length) ∧
    ((∃ u, run st k (initial v i out) = some u ∧ exit u.pc) ↔ k = bill st i j ok ops.length) ∧
    ∀ u, run st k (initial v i out) = some u →
      Trail st k (initial v i out) u ∧ Trail st (bill st i j ok ops.length-k) u t :=
  a.path.first a.exited k

#print axioms execute
#print axioms total
#print axioms Outcome.exited
#print axioms Outcome.first

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
