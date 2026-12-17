import FormLang.Stage2.LinuxStartOccurrence
import FormLang.Stage2.ProofFileProgress

/-!
# Issuing the mode-3 journal after the physical proof verdict

Cut the continuation of the compiler's own caller, not a new dispatch
with a reconstructed output buffer. Keep the READ, normalization and
proof witnesses inside that call. The exit and log continuation belong
to the caller resumed after this particular file-service RET.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Deep Window Event Action)
open HostedDriver (Build Transfer Thread Conclusion service implementation)
open HostedFile.Journal
open HostedFile.Install (Device)
open HostFile (Directory)
open ProofGate (receiptAny)
open ProofInbox (regular)

universe v
variable {j : Build} {w : Window} {prog file : Bytes} {x final : State} {k : Transfer}
  {logs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {rs : List Row}
  {d : Deep w 256} {e : Deep d.host 256}

/-- Dispatch using the same nested frame, reused after slot 23 returned. -/
structure Output (j : Build) (k : Transfer) {w : Window} (d : Deep w 256) (file : Bytes)
    (offset : Nat) (caller endState : State) (logs : List Event) (rs : List Row) : Prop where
  packets : rs.map Row.event = k.packets
  cut : ∃ site sender u v post start a b,
    Thread j k w [k.compile] offset caller (site+31) sender [] ∧
    Action j.seed w (service k) [k.compile] k.publish site sender u 0x348 v post ∧
    HostPort.Nested.Run j.seed d k.publish site u v ProofGate.FileSlot.service
      (ProofGate.FileSlot.impl j.seed d.host) k.packets start a b ∧
    Flow j.seed d.host [] start a returnIP b rs ∧
    Publication j.seed d.host a k.publish.before j.rd j.wr k.output rs b j.target file ∧
    Thread j k w [k.compile,k.publish] (site+40) post returnIP endState logs

theorem Submission.output (sub : Submission.{v} j k pre ev snap file) {offset : Nat}
    {caller endState : State} (d : Deep w 256)
    (tail : Thread j k w [k.compile] offset caller returnIP endState (k.rest logs)) :
    ∃ rs, Output j k d file offset caller endState logs rs := by
  rw [HostedDriver.Transfer.rest,ite_eq_left sub.checked] at tail
  obtain ⟨site,sender,u,_,v,post,before,act,body,after⟩ :=
    HostPort.Realized.at_event (es := []) tail
  obtain ⟨rfl,called⟩ := HostedDriver.Body.publisher_only (d := d) body sub.receipt.command.1
  obtain ⟨start,a,b,nested,native⟩ := called.ran
  obtain ⟨rs,packets,pub⟩ := capture native sub.receipt.prepared sub.receipt.command.2
  obtain ⟨pc,addr,flow⟩ := pub.flow
  have slot := nested.launched.slot
  rw [sub.receipt.command.1,addr] at slot
  cases Nat.add_left_cancel (Option.some.inj slot)
  exact ⟨rs,packets,site,sender,u,v,post,start,a,b,before,act,nested,flow,pub,after⟩

/-- The physical compilation and publication for this submission. -/
structure Issued (j : Build) {w : Window} (d : Deep w 256) (e : Deep d.host 256)
    (prog : Bytes) (x final : State) (k : Transfer) (logs pre : List Event) (ev : Event)
    (snap : TermQuote.Snapshot) (file : Bytes) (rs : List Row) : Prop where
  submission : Submission.{v} j k pre ev snap file
  chain : ∃ y z t pc a b ip caller u v post start l r,
    Loaded j w prog x y z ∧ Conclusion j (initial w z) k t logs ∧
    Driver.Run j.seed d z final (service k) (implementation j k d.host) (k.issued ++ logs) pc a b t ∧
    Thread j k d.host [] pc a (ip+31) caller [] ∧
    Action j.seed d.host (service k) [] k.compile ip caller u 0x348 v post ∧
    HostPort.Nested.Run j.seed e k.compile ip u v
      (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
      (HostedCompile.implementation j.seed e.host j.fuel j.input j.world) k.calls start l r ∧
    HostPort.Returned e.host l k.compiler r ∧ Reads j e.host start l returnIP r k.calls ∧
    (∀ m, Measurement j m → HostedCompile.Occurrence j.seed e.host j.fuel j.input j.world start l
      returnIP r k.calls j.root j.files j.plan (HostedDriver.requestState k.caller) m false) ∧
    HostedCompile.Link.{v} j.seed e.host j.fuel j.input j.world j.files j.plan snap
      start l r pre ev k.compiler ∧ Output j k e file (ip+40) post b logs rs

theorem Completed.issued (run : Completed.{v} j w prog x final k logs)
    (sub : Submission.{v} j k pre ev snap file) :
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ rs, Issued.{v} j d e prog x final k logs pre ev snap file rs := by
  obtain ⟨d,e,y,z,t,pc,a,b,ip,caller,u,v,post,start,l,r,loaded,c,path,before,act,tail,call,
    ret,reads,normal,proof⟩ := run.history.chain
  obtain ⟨rs,out⟩ := sub.output e tail
  exact ⟨d,e,rs,sub,y,z,t,pc,a,b,ip,caller,u,v,post,start,l,r,loaded,c,path,before,act,call,ret,
    reads,normal,proof _ _ _ _ sub.proof,out⟩

namespace Issued
variable (h : Issued.{v} j d e prog x final k logs pre ev snap file rs)
include h

theorem publication : rs.map Row.event = k.packets ∧
    ∃ a b, Publication j.seed e.host a k.publish.before j.rd j.wr k.output rs b j.target file := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := h.chain
  obtain ⟨_,_,_,_,_,_,a,b,_,_,_,_,pub,_⟩ := out.cut
  exact ⟨out.packets,a,b,pub⟩

theorem command : Command j w prog x final k logs := by
  obtain ⟨y,z,t,pc,a,b,_,_,_,_,_,_,_,_,load,c,path,_⟩ := h.chain
  exact ⟨y,z,t,pc,a,b,d,load,c,path⟩

/-- A return code is detected at the actual renameat, not reconstructed
from the abstract directory. No OS hypothesis is needed to read RAX. -/
theorem status : (final.reg .rdi).toNat = if renamed (exchanges rs) then 0 else 1 := by
  obtain ⟨_,_,pub⟩ := h.publication.2
  have pass : k.Passed ↔ renamed (exchanges rs) = true := by
    rw [HostedDriver.Transfer.Passed,and_iff_right h.submission.checked,pub.renamed_iff_pass]
  simp only [h.command.exit.2.2.1,pass]

theorem success : (final.reg .rdi).toNat = 0 ↔ renamed (exchanges rs) = true := by
  rw [h.status]
  cases renamed (exchanges rs) <;> simp

end Issued

end FormLang.Stage2.LinuxStart
