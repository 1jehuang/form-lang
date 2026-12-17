import FormLang.Stage2.HostedCompileObservations
import FormLang.Stage2.HostedCompileRootFailure
import FormLang.Stage2.HostedCompileRoundFailure
import FormLang.Stage2.HostedCompileSiblingFailure
import FormLang.Stage2.HostedCompileModuleFailure
import FormLang.Stage2.ProofUnifiedReceipt

/-!
# A returning compiler without a source plan

The decoder first tries to read the closure, then plans that very set of
files. A bad file is the last call, never an observed successful snapshot.
In the overlength case even the file-slot packet list is empty. Resolution
and module errors are also possible after only successful file calls.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify address imageBase)
open HostPort (Window Stack Deep Request Realized)
open HostPort.Nested (Isolated)
open HostPort.CheckedIO (Endpoint)
open ProofGate

variable {seed : Bytes} {ev : Event} {w : Window} {ip start : Nat} {x a b y : State}
  {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event}

open ProofSource (Plan)
open ProofInbox (Path Root Directory)
open ProofInbox.Metadata (Inputs)
open Resolve (Frontend Schedule Mounted Initial Arguments)
open HostPort (Provides Action Fits Replies Command)
open ProofDriver.Budget (ports)

variable {e : Inputs} {world : Directory} {files : Files} {p : Plan} {r : Root} {src : List Nat}
  {file : Bytes} {snap : TermQuote.Snapshot} {s t u z : St} {fs gs : List Event} {fuel : Nat}

open ProofInbox (observations load ReadRounds)
open Resolve (BadRead RoundFailure FailedSibling LongRead names filesAt)
open ProofImports (File Resolved)
open ProofJobs (Cells)

variable {before : List File} {name imp root : Cells} {later : List Cells} {code count : Nat}

def admission (e : Inputs) := (load (observations e.env) e.path).bind (ProofGate.plan true)

theorem admitted (loaded : load (observations e.env) e.path = some files) (src : From true files p) :
    admission e = some p := by rw [admission,loaded,Option.bind_some,plan_iff]; exact src

theorem no_receipt (none : admission e = none) (seed : Bytes) (tr : Transcript) (file : Bytes) :
    receiptAny seed (observations e.env) e.path tr file = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,fs,loaded,ok⟩ := checksAny.mp yes
  rcases verifyAny_iff.mp ok with s | v
  · obtain ⟨_,_,_,_,h⟩ := verify_iff.mp s
    cases none.symm.trans (admitted loaded h.source)
  obtain ⟨_,_,h⟩ := ProofVector.source_of_verify v
  cases none.symm.trans (admitted loaded h.source)

/-- Exact sequence: the successful input schedule and, at most, a single
failed read at its end. Only local calls can occur between those reads. -/
structure Early (seed : Bytes) (e : Inputs) (world : Directory) (s z : St) (es : List Event) : Prop where
  path : Run B.entry s B.halt z es
  args : Arguments s z
  code : (21 ≤ z.mem 75 ∧ z.mem 75 ≤ 32) ∨ z.mem 75 = 64
  denied : admission e = none
  trace : ∃ jobs prior tail, Schedule seed e world jobs prior ∧ es = prior ++ tail ∧
    (tail = [] ∨ ∃ ev, tail = [ev] ∧ ((∃ q, BadRead e world q ev) ∨ LongRead ev))

namespace Early
variable (h : Early seed e world s z es)
include h

theorem nonzero : z.mem 75 ≠ 0 := by have := h.code; omega

theorem services (rd : HostedFile.ReadReplies) (wr : HostedFile.WriteReplies) :
    Services seed fuel e world es := by
  obtain ⟨jobs,prior,tail,calls,rfl,last⟩ := h.trace
  refine calls.services.append ?_
  intro ev hit
  rcases last with rfl | ⟨_,rfl,bad⟩
  · cases hit
  cases List.mem_singleton.mp hit
  rcases bad with ⟨_,bad⟩ | long
  · exact .bad bad
  exact .malformed rd wr long

theorem commands : ∀ ev ∈ es, ev.command ≠ 21 ∧ ev.command ≠ 37 ∧
    (ev.command = 20 → ev.before 50000 ≤ 2) := by
  obtain ⟨jobs,prior,tail,calls,rfl,last⟩ := h.trace
  refine List.forall_mem_append.mpr ⟨?_,?_⟩
  · clear h last
    induction calls with
    | nil => simp
    | silent localCall _ ih =>
      refine List.forall_mem_cons.mpr ⟨?_,ih⟩
      cases localCall with
      | reset c => have := c.command; omega
      | guest lo hi => omega
    | file a _ ih =>
      obtain ⟨_,_,_,_,req,_⟩ := a.request
      have := a.command
      exact List.forall_mem_cons.mpr ⟨⟨by omega,by omega,fun _ => req.reading⟩,ih⟩
  intro ev hit
  rcases last with rfl | ⟨_,rfl,bad⟩
  · cases hit
  cases List.mem_singleton.mp hit
  rcases bad with ⟨_,b⟩ | b
  · obtain ⟨_,_,_,_,req,_⟩ := b.request
    have := b.command
    exact ⟨by omega,by omega,fun _ => req.reading⟩
  have := b.command
  have := b.reading
  omega

end Early

variable (ok : verify seed = true) (page : Ingress.Page) (wr : HostedFile.WriteReplies)
  (mount : Mounted e world) (initial : Initial e r s)
include page wr mount initial

theorem earlyRootExact (failed : ProofInbox.source (observations e.env) e.path 3500000 131072 = none) :
    ∃ z ev, Early seed e world s z [ev] ∧ BadRead e world e.path ev ∧
      RootCopy.Failed ev.after ∧ z.mem = Isa.upd ev.after 75 (if ev.after 50005 = 1 then 21 else 64) := by
  obtain ⟨z,ev,path,args,bad,why,result⟩ := Resolve.rootFailureExact page wr mount initial failed
  have status : z.mem 75 = if ev.after 50005 = 1 then 21 else 64 := by rw [result]; rfl
  refine ⟨z,ev,⟨path,args,?_,?_,[],[],[ev],.nil,rfl,Or.inr ⟨ev,rfl,Or.inl ⟨_,bad⟩⟩⟩,bad,why,result⟩
  · split at status <;> omega
  simp [admission,ProofInbox.load,ProofInbox.readRoot,ProofInbox.rootName_iff.mpr initial.valid,failed]

theorem earlyRoot (failed : ProofInbox.source (observations e.env) e.path 3500000 131072 = none) :
    ∃ z ev, Early seed e world s z [ev] ∧ BadRead e world e.path ev ∧
      z.mem 75 = if ev.after 50005 = 1 then 21 else 64 := by
  obtain ⟨z,ev,run,bad,_,mem⟩ := earlyRootExact (seed := seed) (wr := wr) page mount initial failed
  exact ⟨z,ev,run,bad,by rw [mem]; rfl⟩

include ok

theorem earlyRoundsExact (bad : RoundFailure (observations e.env) e.path r files) :
    ∃ z es, Early seed e world s z es ∧ Resolve.RoundRejected seed e world r files s z es := by
  obtain ⟨z,es,h⟩ := Resolve.rejectRounds ok page wr mount initial bad
  have := h.range
  exact ⟨z,es,⟨h.path,h.args,by omega,by rw [admission,bad.load_none]; rfl,
    _,es,[],h.calls,(List.append_nil _).symm,.inl rfl⟩,h⟩

theorem earlySiblingExact (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedSibling e r files before name later) :
    ∃ z u pre mid ev, Early seed e world s z ((pre ++ mid) ++ [ev]) ∧
      Resolve.ReachedRounds seed e world r files s u pre ∧
      Resolve.SiblingStopped seed e world r before name u z mid ev := by
  obtain ⟨u,pre,h⟩ := Resolve.reachRounds ok page wr mount initial rounds
  obtain ⟨z,mid,ev,c⟩ := Resolve.failSibling ok page wr mount rounds bad h.toHeld
  have := c.status
  refine ⟨z,u,pre,mid,ev,⟨?_,h.args.trans c.args,by omega,?_,_,_,_,h.calls.append c.calls,
    rfl,.inr ⟨ev,rfl,.inl ⟨_,c.last⟩⟩⟩,h,c⟩
  · rw [List.append_assoc]; exact h.path.trans c.path
  rw [admission,Resolve.load_none_of_step rounds bad.step_none]; rfl

theorem earlyModuleExact (loaded : load (observations e.env) e.path = some files)
    (res : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code count) :
    ∃ z u pre mid, Early seed e world s z (pre ++ mid) ∧
      Resolve.Acquired seed e world r files s u pre imp root ∧
      Resolve.ModuleFailureExact seed imp root code count u z mid := by
  obtain ⟨u,pre,h⟩ := Resolve.acquire ok page wr mount initial loaded res
  obtain ⟨z,mid,c⟩ := Resolve.module_failure_exact ok h.ready res bad
  have := c.bound
  have silent : Schedule seed e world [] mid := by
    simpa using (Schedule.prepend (e := e) (world := world) c.localCalls .nil)
  exact ⟨z,u,pre,mid,⟨h.path.trans c.path,h.args.trans c.args,by omega,
    by rw [admission,loaded,Option.bind_some,bad.no_gate_plan res],_,_,[],h.calls.append silent,
    (List.append_nil _).symm,.inl rfl⟩,h,c⟩

theorem earlyRounds (bad : RoundFailure (observations e.env) e.path r files) :
    ∃ z es, Early seed e world s z es ∧ z.mem 75 = 21 + (Resolve.answer files).1 := by
  obtain ⟨z,es,run,h⟩ := earlyRoundsExact (wr := wr) ok page mount initial bad
  exact ⟨z,es,run,h.diag⟩

theorem earlySibling (rounds : ReadRounds (observations e.env) e.path r files)
    (bad : FailedSibling e r files before name later) :
    ∃ z es ev, Early seed e world s z (es ++ [ev]) ∧ BadRead e world (ProofInbox.sibling r.dir name) ev ∧
      z.mem 75 = if ev.after 50005 = 1 then 22 else 27 := by
  obtain ⟨z,_,_,_,_,run,_,c⟩ := earlySiblingExact (wr := wr) ok page mount initial rounds bad
  exact ⟨z,_,_,run,c.last,c.diag⟩

theorem earlyModule (loaded : load (observations e.env) e.path = some files)
    (res : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code count) :
    ∃ z es, Early seed e world s z es ∧ z.mem 75 = 27 + code ∧
      z.mem (16777216 + 524286) = code ∧ z.mem (16777216 + 524285) = count := by
  obtain ⟨z,_,_,_,run,_,c⟩ := earlyModuleExact (wr := wr) ok page mount initial loaded res bad
  exact ⟨z,_,run,c.diagnostic,c.status,c.count⟩

end FormLang.Stage2.HostedCompile
