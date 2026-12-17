import FormLang.Stage2.HostedCompileOutcome
import FormLang.Stage2.HostedDriverInstall
import FormLang.Stage2.HostedDriverEntry
import FormLang.Stage2.HostedDriverLogNativePrint

/-!
# The normal driver chooses the only possible publication

The caller's requests are determined by its operands, the compiler's
actual result and (only on success) the file service's returning state.
The mount, file packets and finite proof budget are inputs. There is no
input ELF, compiler status, checked proof transcript or rename verdict.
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

structure Build where
  seed : Bytes
  fuel : Nat
  input : ProofInbox.Metadata.Inputs
  world : ProofInbox.Directory
  root : ProofInbox.Root
  files : Files
  plan : ProofSource.Plan
  target : Parts
  rd : ReadReplies
  wr : WriteReplies

structure Origin (j : Build) : Prop where
  verified : LinuxSeed.verify j.seed = true
  mount : HostedCompile.Resolve.Mounted j.input j.world
  loaded : ProofInbox.load (ProofInbox.observations j.input.env) j.input.path = some j.files
  source : From true j.files j.plan

structure Launch (j : Build) (x s : St) : Prop where
  path : Run B.entry x B.normal s []
  ready : Ready j.input j.root j.target s
  indexed : ∃ t, Table.Indexed x.mem t ∧ ArgvResult t s

def requestState (s : St) : HostedCompile.St := ⟨fun _ => 0,header s⟩

/-- The placeholder in the no-publication case is ignored by both the
caller and its trace. In particular it is not a returned file command. -/
structure Transfer where
  caller : St
  compiler : HostedCompile.St
  calls : List Event
  output : HostedFile.St
  packets : List Event

namespace Transfer
variable (k : Transfer)
abbrev result := k.compiler.mem
abbrev reply := k.output.mem
abbrev compile := compileEvent k.caller k.result
abbrev publish := publishEvent k.caller k.result k.reply
abbrev issued := events k.caller k.result k.reply
abbrev final := finish k.caller k.result k.reply
def Passed := k.result 75 = 0 ∧ k.reply 50005 = 1
end Transfer

abbrev Compiled (j : Build) (s : St) :=
  Finished j.seed j.fuel j.input j.world j.root j.files j.plan (requestState s)

abbrev Judged (j : Build) (k : Transfer) := Transaction j.seed j.fuel j.input j.world
  j.root j.files j.plan (requestState k.caller) k.compiler

structure HandOff (j : Build) (x : St) (k : Transfer) : Prop where
  launch : Launch j x k.caller
  compiled : Compiled j k.caller k.compiler k.calls
  issue : k.result 75 = 0 → FileCall k.publish j.rd j.wr k.output k.packets
  absent : k.result 75 ≠ 0 → k.packets = []

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}


theorem Launch.fit (h : Launch j x s) : Fits (requestState s) :=
  ⟨fun _ => show 0 < 2^64 by decide,compile_bounded h.ready.bounded (by have := h.ready.source.hi; omega)⟩

theorem LogPath.transfer {m n : Mem} {a : Nat} {raw : Bytes} (p : LogPath m a raw)
    (last : a + raw.length < 200000) (same : ∀ i, DriverWord i → n i = m i) : LogPath n a raw := by
  have lo := p.lo
  have cells : HostPath.cells n a (raw.length+1) = HostPath.cells m a (raw.length+1) := by
    apply HostedFile.cells_eq
    intro i hi
    exact same _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))
  refine ⟨lo,p.hi,p.short,?_⟩
  rw [HostPath.through_exact,cells]
  exact HostPath.through_exact.mp p.words

theorem LogLiteral.transfer {m n : Mem} {id : Nat} (p : LogLiteral m id) (small : id < 1000)
    (same : ∀ i, (1000 ≤ i ∧ i < 3000) ∨ (300000 ≤ i ∧ i < 332768) → n i = m i) :
    LogLiteral n id := by
  have ptr := same (1000+id) (.inl ⟨by omega,by omega⟩)
  have len := same (2000+id) (.inl ⟨by omega,by omega⟩)
  constructor
  · rw [ptr]; exact p.lo
  · rw [ptr,len]; exact p.hi
  · rw [len]; exact p.positive
  · rw [ptr,len]; intro i hi
    have := p.lo
    have := p.hi
    rw [same _ (.inr ⟨by omega,by omega⟩)]
    exact p.bytes i hi

theorem Launch.output (h : Launch j x s) (run : Compiled j s z es) :
    HostPath.Valid z.mem (s.regs R.out) 3 j.target :=
  ⟨(h.ready.target.transfer h.ready.targetEnd run.args).words,h.ready.out.window,
    h.ready.out.separated,h.ready.out.legal⟩

theorem Launch.transfer (h : Launch j x s) (run : Compiled j s z es) :
    ∃ k, HandOff j x k := by
  by_cases yes : z.mem 75 = 0
  · obtain ⟨_,_,_,_,_,tr⟩ := run.checked yes
    obtain ⟨_,_,_,pre,post,_⟩ := tr.chain
    obtain ⟨f,fs,path,reply,_⟩ := run_checked post pre.source (h.output run) (run.fits h.fit).mem j.rd j.wr
    exact ⟨⟨s,z,es,f,fs⟩,h,run,fun _ => ⟨rfl,path,reply,rfl⟩,fun no => (no yes).elim⟩
  exact ⟨⟨s,z,es,⟨fun _ => 0,z.mem⟩,[]⟩,h,run,fun pass => (yes pass).elim,fun _ => rfl⟩

/-- A missing proof measurement identifies the actual request prefix.
It supplies neither a failure report nor permission to publish. -/
def Gap (j : Build) (x : St) := ∃ s z es, Launch j x s ∧
  PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan (requestState s) z es

theorem Origin.transfer (o : Origin j) (page : ProofGate.Ingress.Page)
    (initial : Entry.Input j.input j.root j.target x) : Gap j x ∨ ∃ k, HandOff j x k := by
  obtain ⟨s,path,ready,idx⟩ := Entry.prepare_indexed initial
  have h : Launch j x s := ⟨path,ready,idx⟩
  rcases HostedCompile.outcome o.verified page j.wr o.mount ready.initial h.fit o.loaded o.source j.fuel with
    ⟨_,_,gap⟩ | ⟨_,_,run⟩
  · exact .inl ⟨_,_,_,h,gap⟩
  exact .inr (h.transfer run)

end FormLang.Stage2.HostedDriver
