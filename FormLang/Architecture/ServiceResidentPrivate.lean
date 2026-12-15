import FormLang.Architecture.ServiceResidentSame
import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentCallsLive
import FormLang.Architecture.ServicePilotTickPoint

/-! User instruction boundaries, including the pending RET. Fetch queries and
operand translations refer to the actual machine, not its replay partner. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.UserSafety
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickReplay (Segment)
open ServicePilotTickPoint (Point)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes Text)
open ServicePilotLoadedRun (load)

structure Safe (ram : Bytes) (x : XSt) (pc : Nat) : Prop where
  ready : BootCacheWalk.Ready resident .a x.m
  text : Text (load resident ram) x
  fetch : ServiceResidentCalls.Fetch resident ram x
  pending : ∃ i len, decodeAt (bytes x) pc = some (i,len) ∧
    0x200030 ≤ pc ∧ 0 < len ∧ pc + len ≤ 0x2001a2
  access : ∀ {i len}, decodeAt (bytes x) pc = some (i,len) →
    ∀ {wr addr width}, attempt x i = some (wr,addr,width) → Private x wr addr width

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {prev next z out x y : XSt} {b m k pc credit : Nat}

theorem reference (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) : Safe ram y pc := by
  have pre := call.decoded.run.every_prefix seg
  have live := call.every seg
  have text := (Common.text ram y).mpr pre.text
  have e := call.execution
  have tr := ServicePilotTextFetch.loaded_prefix ram e.start.entry e.run
    (call.decoded.run.trace_iff.mp seg)
  obtain ⟨i,l,d,lo,pos,hi,-⟩ := pre.next
  exact ⟨Same.ready live.timer.ready, text, ServiceResidentCalls.fetch resident_image text tr,
    ⟨i,l,d,lo,pos,hi⟩, fun {_ _} d {_ _ _} a => live.access d a⟩

variable {call : SafeCall ram s prev q next b u z out m}

theorem resumed (point : Point call v credit pc y x k) : Safe ram x pc := by
  have r := point.matched
  have pre := call.decoded.run.every_prefix r.reference
  have text := (Common.text ram x).mpr (r.sync.text pre.text)
  have tr := ServicePilotTickPages.text r.sync.ready r.sync.valid
  exact ⟨Same.ready r.sync.ready, text, ServiceResidentCalls.fetch resident_image text tr,
    r.pending, fun {_ _} d {_ _ _} a => ((r.operand d).2.2 a).safe⟩

theorem reference_bound (call : SafeCall ram s prev q next b u z out m)
    (seg : Segment (entryState s prev q u) pc y k) : k ≤ m :=
  (call.decoded.run.every_prefix seg).bound

theorem resumed_bound (point : Point call v credit pc y x k) : k ≤ m :=
  reference_bound call point.matched.reference

#print axioms reference
#print axioms resumed
#print axioms reference_bound
#print axioms resumed_bound
end FormLang.Architecture.ServiceResidentWitnessElf.UserSafety
