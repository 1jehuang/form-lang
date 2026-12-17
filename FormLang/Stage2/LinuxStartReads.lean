import FormLang.Stage2.LinuxStartJournal
import FormLang.Stage2.HostedCompileReadOrder

/-!
# Acquisition occurrences in an ordinary Linux command

Keep both the file list position and the issuing and resuming compiler
states. Comparing directory values alone would lose repeated paths and
would not identify the call returning a particular source.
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

open HostedCompile (SourceAt FileSite fetch EarlyFiles)
open HostedCompile.Resolve (names)
variable {a b : State} {start stop : Nat} {calls after : List Event}
  {q : ProofInbox.Path} {src : ProofJobs.Cells}

/-- Every nested file call in a planned compilation is a successful read,
even if later compilation fails or its proof audit is incomplete. -/
theorem Reads.at_call (h : Reads j w start a stop b calls) (pos : calls = pre ++ ev :: after)
    (cmd : ev.command = 20) :
    ∃ d : Deep w 256, ∃ q src, SourceAt j.seed d j.fuel j.input j.world
      start a stop b pre ev after q src := by
  obtain ⟨d,q,src,ip,_,u,v,_,_,_,_,before,action,run,rest,_,seen,_⟩ := h.physical pre ev after pos cmd
  obtain ⟨q',src',read⟩ := h.sources ev (List.mem_iff_append.mpr ⟨_,_,pos⟩) cmd
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans read.fetch_eq))
  obtain ⟨_,_,_,_,req,res,_⟩ := read.request
  have site : FileSite j.seed w j.fuel j.input j.world start a stop b pre ev after ip u v :=
    ⟨_,_,before,action,rest⟩
  exact ⟨d,_,_,site.input_site run req res,read⟩

/-- Conversely every position in the ordered acquisition has its own
physical read, including the nth occurrence of any repeated source. -/
theorem Reads.occurrence (h : Reads j w start a stop b calls) {left right}
    (pos : names j.input.path j.root.dir j.files = left ++ (q,src) :: right) :
    ∃ pre ev after, calls = pre ++ ev :: after ∧ pre.filterMap fetch = left ∧
      after.filterMap fetch = right ∧ ∃ d : Deep w 256,
        SourceAt j.seed d j.fuel j.input j.world start a stop b pre ev after q src := by
  obtain ⟨l,r,cut,first,last⟩ := List.filterMap_eq_append_iff.mp (h.order.trans pos)
  obtain ⟨skip,ev,after,eq,silent,got,endEq⟩ := List.filterMap_eq_cons_iff.mp last
  have split : calls = (l ++ skip) ++ ev :: after := by rw [cut,eq,List.append_assoc]
  have cmd : ev.command = 20 := by
    by_cases ok : ev.command = 20
    · exact ok
    simp [fetch,ok] at got
  obtain ⟨d,_,_,call⟩ := h.at_call split cmd
  cases Option.some.inj (call.read.fetch_eq.symm.trans got)
  exact ⟨_,_,_,split,by rw [List.filterMap_append,first,List.filterMap_eq_nil_iff.mpr silent,
    List.append_nil],endEq,d,call⟩

/-- Source and output witnesses have the very same handoff and final
command history. Use SourceAt.body for the bytes at a given position. -/
theorem Issued.inputs (h : Issued.{v} j d e prog x final k logs pre ev snap file rs) :
    ∃ ip u v pc a b post endState,
      HostPort.Nested.Run j.seed e k.compile ip u v
        (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
        (HostedCompile.implementation j.seed e.host j.fuel j.input j.world) k.calls pc a b ∧
      Reads j e.host pc a returnIP b k.calls ∧
      (∃ sender, Action j.seed d.host (service k) [] k.compile ip sender u 0x348 v post) ∧
      Output j k e file (ip+40) post endState logs rs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,act,call,_,reads,_,_,out⟩ := h.chain
  exact ⟨_,_,_,_,_,_,_,_,call,reads,⟨_,act⟩,out⟩

/-- A pre-plan refusal can end with an unusable read or a malformed
request. Neither is silently dropped from the compiler history. -/
theorem FailureHistory.inputs (h : FailureHistory j w prog x final k logs) :
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
    ∃ ip u v pc a b,
      HostPort.Nested.Run j.seed e k.compile ip u v
        (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
        (HostedCompile.implementation j.seed e.host j.fuel j.input j.world) k.calls pc a b ∧
      EarlyFiles j.seed f j.fuel j.input j.world pc a returnIP b k.calls ∧
      (final.reg .rdi).toNat = 1 ∧ k.packets = [] := by
  obtain ⟨d,e,f,_,_,_,_,_,_,ip,_,u,v,_,pc,a,b,_,_,_,_,_,_,call,_,_,files,_⟩ := h.chain
  have reject := h.run
  exact ⟨d,e,f,ip,u,v,pc,a,b,call,files,reject.exit.2.2.1,reject.no_publish.2.1⟩

end FormLang.Stage2.LinuxStart
