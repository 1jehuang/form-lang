import FormLang.Stage2.HostedCompileEarly
import FormLang.Stage2.HostedDriverMotion

/-!
# The failure continuation before proof planning

An early compiler return uses the same normal dispatch, even when no
file loaded. The only events are compilation and two stderr writes. No
name pointer or output packet is consulted and word 64 stays at one.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Bounded Fits)
open ProofGate (From Files)
open HostedCompile (Finished PendingAudit Transaction FileCall FileRun Invoked)
open HostedCompile.Resolve (DriverWord)
open HostedFile (ReadReplies WriteReplies)
open Entry (header Ready)

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}

open HostPort (Window Deep Stack Request Realized Action)
open HostPort.Nested (Isolated)
open HostPort.Log (text)
open LinuxExec (State returnIP)

variable {w : Window} {d : Deep w 256} {ip exit start : Nat} {a b y u v caller post : State}

open HostedCompile (Early)

/-- This offset comes from the loaded resource table, not a layout
hypothesis on a rejected sibling name. -/
theorem Launch.suffix (h : Launch j x s) : (requestState s).mem 1013 = 300157 := by
  obtain ⟨_,idx,parsed⟩ := h.indexed
  change header s 1013 = _
  rw [header,compile_frame _ _ _ (.inr (by decide)) (by decide)]
  exact (parsed.frame _ (by decide) (by decide)).trans idx.pointer

def discard (s : St) (z : HostedCompile.St) (es : List Event) : Transfer :=
  ⟨s,z,es,⟨fun _ => 0,z.mem⟩,[]⟩

structure EarlyExit (j : Build) (x : St) (k : Transfer) (t : St) (logs : List Event) : Prop where
  launch : Launch j x k.caller
  rejected : Early j.seed j.input j.world (requestState k.caller) k.compiler k.calls
  empty : k.packets = []
  tail : Run B.fail k.final B.halt t logs
  diagnostic : Diagnostic k.final t logs

namespace EarlyExit
variable (h : EarlyExit j x k t es)
include h

theorem failed : k.result 75 ≠ 0 := h.rejected.nonzero

theorem returning : Returning j k :=
  ⟨h.rejected.path,h.rejected.services j.rd j.wr,fun ok => (h.failed ok).elim⟩

theorem path : Run B.entry x B.halt t (k.issued ++ es) := by
  have start := h.launch.path.silentThen (normal_run _ h.launch.ready.normal k.result k.reply)
  rw [destination,ite_eq_right (fun pass => h.failed pass.1)] at start
  exact start.trans h.tail

theorem frame : ∀ i, DriverWord i → k.final.mem i = header k.caller i := by
  rw [Transfer.final,finish,ite_eq_right h.failed]
  exact h.rejected.args

theorem status : t.mem 64 = 1 :=
  h.diagnostic.status.trans ((h.frame 64 (.inl rfl)).trans h.launch.ready.status)

theorem code : k.final.regs R.err = k.result 75 ∧
    ((21 ≤ k.final.regs R.err ∧ k.final.regs R.err ≤ 32) ∨ k.final.regs R.err = 64) := by
  have eq : k.final.regs R.err = k.result 75 := by rw [Transfer.final,finish,ite_eq_right h.failed]; rfl
  exact ⟨eq,eq.symm ▸ h.rejected.code⟩

theorem pairs : es.map logPair =
    [(k.final.mem (1000 + k.result 75),k.final.mem (2000 + k.result 75)),(3000,1)] := by
  rw [← h.code.1]; exact h.diagnostic.receipt_pairs h.code.2

theorem printReady : Diagnostic.PrintReady k.final es := by
  have err := h.code.2
  have impossible : ¬(k.final.regs R.err = 60 ∨ k.final.regs R.err = 61) := by omega
  exact h.diagnostic.printReady ⟨h.launch.errorText h.frame (by omega),(h.launch.punctuation h.frame).1,
    fun n => (impossible n).elim,fun n => (impossible n).elim,fun n => (impossible n).elim,
    fun n => (impossible n).elim⟩

theorem issued : k.issued = [k.compile] := by
  rw [Transfer.issued,events,ite_eq_right h.failed]

theorem commands : (k.issued ++ es).map HostPort.Event.command = [23,3,3] := by
  have count := congrArg List.length h.pairs
  have two : es.length = 2 := by simpa using count
  have logs : es.map HostPort.Event.command = List.replicate es.length 3 :=
    List.map_eq_replicate_iff.mpr h.printReady.command
  rw [h.issued,List.map_append,logs,two]; rfl

theorem allowed : ∀ ev ∈ k.issued ++ es, Allowed k ev := by
  rw [h.issued,List.singleton_append]
  exact List.forall_mem_cons.mpr ⟨.compiler,fun ev hit => .stderr (h.printReady.command ev hit)
    (h.printReady.packet ev hit) (h.printReady.bounds ev hit)⟩

theorem contract : HostPort.Contract (service k) (k.issued ++ es) := by
  have bound := (h.returning.path.fits h.launch.fit h.returning.services.replies).mem
  exact Allowed.contract h.allowed (List.forall_mem_append.mpr
    ⟨replies k.caller bound (fun yes => (h.failed yes).elim),h.diagnostic.replies⟩)

end EarlyExit

theorem Launch.exit_early (h : Launch j x s) (bad : Early j.seed j.input j.world (requestState s) z es) :
    ∃ t logs, EarlyExit j x (discard s z es) t logs := by
  let k := discard s z es
  have err : k.final.regs R.err = z.mem 75 := by
    rw [Transfer.final,finish,ite_eq_right (show k.result 75 ≠ 0 from bad.nonzero)]; rfl
  have code := bad.code
  obtain ⟨_,_,path,diag⟩ := fail_diagnostic k.final (by omega) (by omega)
  exact ⟨_,_,h,bad,rfl,path,diag⟩

end FormLang.Stage2.HostedDriver
