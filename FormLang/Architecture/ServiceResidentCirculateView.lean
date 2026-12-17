import FormLang.Architecture.ServiceResidentCirculateCut
import FormLang.Architecture.ServiceResidentCirculateService
import FormLang.Architecture.ServiceResidentCirculateWire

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
/-- The reference bill is a disjoint sequence of charges, not one
instruction interpreter. Every cut exposes the actual corresponding
controller clock, except for the explicitly marked guest event. -/
inductive Cut (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (dev : Preemption.Device) (ie : Bool) (u w : Status) (irq : Mask.Supply) (r : Row) :
    Nat → Prop where
  | scan {j q} : j < cost r.first r.call →
      Advance.run j (start r.first r.input) = some q →
      Advance.Keeps (start r.first r.input).cpu q.cpu → Advance.Checked q →
      Cut ram origin h dev ie u w irq r j
  | issue {j q} : j < Repeat.toll r.sel r.entry →
      Repeat.drive origin ie u w irq j (.issue r.io (Packet.entry r.sel)) = some (.issue r.io q) →
      Issue.drive j (Packet.entry r.sel) = some q →
      (∀ v, Issue.Away r.entry.frame.owner v → q.cpu.m.mem v = r.sel.m.mem v) →
      Cut ram origin h dev ie u w irq r (cost r.first r.call + j)
  | work {j} : j < ServiceResident.billed r.entry →
      ServiceCut ram dev r.sel r.entry r.report r.io j →
      Cut ram origin h dev ie u w irq r (cost r.first r.call + Repeat.toll r.sel r.entry + j)
  | publish {j p} : j < Resume.writing r.entry →
      Resume.Quiet j (.answer r.io (Answer.entry r.entry.response r.report.result)) p →
      Resume.OnAnswer ram h.nonce r.entry r.report r.io j p →
      Cut ram origin h dev ie u w irq r (cost r.first r.call + Repeat.toll r.sel r.entry +
        ServiceResident.billed r.entry + j)
  /-- The wire view freezes the input to an in-progress scrub. The
  actual stores and their order are retained by Refusal.Cut. -/
  | wire {j q y} : j ≤ r.ticks →
      Resume.wire origin ie u w irq j (Resume.stop r.io r.report) = some q →
      Refusal.Cut origin r.report.pub ie u w r.io.reads r.io.rx r.io.sent j (r.ticks-j) q y →
      Controller.Sanitized ram r.entry r.report.pending y.base → Admission.Holds r.report.after y.base →
      (∃ i, i ≤ 35 ∧ y.sent = r.io.sent ++ (r.entry.bytes h.nonce).take i) →
      Refusal.run origin ie u w irq (r.ticks-j) q = some r.last →
      Cut ram origin h dev ie u w irq r (cost r.first r.call + Repeat.toll r.sel r.entry +
        Resume.bill r.entry + j)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

theorem Attempt.cut (p : Attempt ram origin h f u w n s es row) (ie : Bool) (irq : Mask.Supply)
    {k : Nat} (le : k ≤ row.price) : Cut ram origin h (f n) ie u w irq row k := by
  by_cases scan : k < cost row.first row.call
  · obtain ⟨q,path,frame,checked⟩ := p.scan.cut scan
    exact .scan scan path frame checked
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt scan)
  by_cases issue : j < Repeat.toll row.sel row.entry
  · obtain ⟨q,path,localRun,keep⟩ := p.issue_cut ie irq (Nat.le_of_lt issue)
    exact .issue issue path localRun keep
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt issue)
  rw [← Nat.add_assoc]
  by_cases work : l < ServiceResident.billed row.entry
  · exact .work work (service_at p.job row.io work)
  by_cases answer : l < Resume.bill row.entry
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt work)
    have lt : j < Resume.writing row.entry := Nat.lt_of_add_lt_add_left answer
    obtain ⟨q,path,obs⟩ := p.job.answer_at row.io j (Nat.le_of_lt lt)
    rw [← Nat.add_assoc]
    exact .publish lt path obs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt answer)
  rw [← Nat.add_assoc]
  have cap : j ≤ row.ticks := by unfold Row.price at le; omega
  obtain ⟨run,done⟩ := p.exchange.execute ie irq
  obtain ⟨q,path⟩ := Option.ne_none_iff_exists'.mp ((Refusal.first run done j).1.mpr cap)
  have go : Resume.wire origin ie u w irq j (Resume.stop row.io row.report) = some q := path
  obtain ⟨_,_,⟨y,cut,safe,held,sent⟩,suffix⟩ := p.wire_at go
  rw [← p.pending] at safe
  exact .wire cap go cut safe held sent suffix

#print axioms Attempt.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
