import FormLang.Stage2.HostedDriverDispatch

/-!
# Occurrences in one physical execution of the driver

The compiler runs exactly at the first CALL, the publisher (when reached)
at the second. Both returns are pinned to the caller that resumes. The
stdout and stderr results are projections of this same execution, not
independent runs started with reconstructed packets.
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

namespace Body
variable (body : Body j k w ev ip a exit v)
include body

theorem compiler_only (cmd : ev.command = 23) :
    exit = 0x348 ∧ Invoked j.seed j.fuel j.input j.world d ev ip a v k.calls k.compiler := by
  cases body with
  | compiler _ run => exact ⟨rfl,run⟩
  | file eq => rw [eq] at cmd; exact False.elim ((by decide : 20 ≠ 23) cmd)
  | stdout n | stderr n => omega

theorem publisher_only (cmd : ev.command = 20) :
    exit = 0x348 ∧ FileRun j.seed d ev ip a v j.rd j.wr k.output k.packets := by
  cases body with
  | file _ _ run => exact ⟨rfl,run⟩
  | compiler eq => rw [eq] at cmd; exact False.elim ((by decide : 23 ≠ 20) cmd)
  | stdout n | stderr n => omega

theorem stderr_only (cmd : ev.command = 3) :
    exit = 0x2a8 ∧ HostPort.Stderr.Service j.seed w ev ip a (text ev) v := by
  cases body with
  | compiler eq => rw [eq] at cmd; exact False.elim ((by decide : 23 ≠ 3) cmd)
  | file eq => rw [eq] at cmd; exact False.elim ((by decide : 20 ≠ 3) cmd)
  | stdout n => omega
  | stderr _ run => exact ⟨rfl,run⟩

omit body in
theorem stdout_only : Reporting.ChecksPrint j.seed w (implementation j k w) := by
  intro hist ev ip a exit v cmd actual
  cases actual with
  | compiler eq => rw [eq] at cmd; exact False.elim ((by decide : 23 ≠ 2) cmd)
  | file eq => rw [eq] at cmd; exact False.elim ((by decide : 20 ≠ 2) cmd)
  | stdout _ run => exact ⟨rfl,run⟩
  | stderr n => omega

end Body

abbrev Transfer.rest (k : Transfer) (logs : List Event) :=
  if k.result 75 = 0 then k.publish :: logs else logs

structure Motion (j : Build) (k : Transfer) (w : Window) (start : Nat) (a b : State)
    (t : St) (logs : List Event) : Prop where
  inside : Thread j k w [] start a returnIP b (k.issued ++ logs)
  returned : HostPort.Returned w a t b

namespace Motion
variable (m : Motion j k w start a b t es)
include m

theorem compiler (d : Deep w 256) :
    ∃ ip caller u v post, Thread j k w [] start a (ip+31) caller [] ∧
      Action j.seed w (service k) [] k.compile ip caller u 0x348 v post ∧
      Invoked j.seed j.fuel j.input j.world d k.compile ip u v k.calls k.compiler ∧
      Thread j k w [k.compile] (ip+40) post returnIP b (k.rest es) := by
  have h := m.inside
  have split : k.issued ++ es = [] ++ k.compile :: k.rest es := by
    unfold Transfer.issued events Transfer.rest; split <;> rfl
  rw [split] at h
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := h.at_event
  obtain ⟨rfl,called⟩ := Body.compiler_only (d := d) body rfl
  exact ⟨_,_,_,_,_,before,act,called,after⟩

theorem published (d : Deep w 256) (yes : k.result 75 = 0) :
    ∃ ip caller u v post, Thread j k w [] start a (ip+31) caller [k.compile] ∧
      Action j.seed w (service k) [k.compile] k.publish ip caller u 0x348 v post ∧
      FileRun j.seed d k.publish ip u v j.rd j.wr k.output k.packets ∧
      Thread j k w [k.compile,k.publish] (ip+40) post returnIP b es := by
  have h := m.inside
  have split : k.issued ++ es = [k.compile] ++ k.publish :: es := by
    rw [Transfer.issued,events,ite_eq_left yes]; rfl
  rw [split] at h
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := h.at_event
  obtain ⟨rfl,called⟩ := Body.publisher_only (d := d) body rfl
  exact ⟨_,_,_,_,_,before,act,called,after⟩

theorem stdout (c : Conclusion j x k t es) (pass : k.Passed) :
    ∃ dec ∈ es, Reporting.DecimalPacket dec ∧
      Reporting.Packets j.seed w (service k) (implementation j k w) [] start a returnIP b k.issued es
        (Reporting.outputs k.reply j.input.path j.target.raw (text dec)) := by
  obtain ⟨report,ready⟩ := c.success pass
  exact report.physical_after ready m.inside Body.stdout_only

theorem stderr (c : Conclusion j x k t es) (bad : ¬k.Passed) (split : es = fs ++ ev :: gs) :
    ∃ ip caller u v post,
      Thread j k w [] start a (ip+31) caller (k.issued ++ fs) ∧
      Action j.seed w (service k) (k.issued ++ fs) ev ip caller u 0x2a8 v post ∧
      HostPort.Stderr.Service j.seed w ev ip u (text ev) v ∧
      Thread j k w ((k.issued ++ fs) ++ [ev]) (ip+40) post returnIP b gs := by
  have h := m.inside
  rw [split,← List.append_assoc] at h
  obtain ⟨_,_,_,_,_,_,before,act,body,after⟩ := h.at_event
  have cmd := ((c.failure bad).logs ev (split.symm ▸ List.mem_append_right _ (.head _))).command
  obtain ⟨rfl,called⟩ := Body.stderr_only body cmd
  exact ⟨_,_,_,_,_,before,act,called,after⟩

end Motion

end FormLang.Stage2.HostedDriver
