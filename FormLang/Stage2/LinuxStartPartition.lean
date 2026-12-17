import FormLang.Stage2.LinuxStartOccurrence

/-!
# Ordinary command classification before a source plan exists

The input fields used by Machine are the image, arguments, mount and
machine environment. The files and plan in a Build are *indices*, not
certificates passed to the executable. Replace both from the actual load
and slot-16 decision. No complete audit, successful parser, exit, installed
file or particular proof result occurs on the left of the theorem.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP view Steps)
open HostPort (Window Deep Event)
open HostedDriver (Build Transfer Launch requestState errorBytes)
open HostedCompile hiding Event
open ProofInbox (observations load)
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)
open ProofDriver (Invocation Same)
open ProofDriver.Budget (invoke)

variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer} {logs : List Event}
  {files : Files} {imp root : Cells} {limit : Nat} {r : Invocation}

universe v
variable {p : ProofSource.Plan}

def indexed (j : Build) (files : Files) (p : ProofSource.Plan) : Build :=
  {j with files := files, plan := p}

theorem Machine.index (h : Machine j w prog x) (files : Files) (p : ProofSource.Plan) :
    Machine (indexed j files p) w prog x :=
  ⟨h.verified,h.mount,h.stack,h.deep,h.isolated,h.args,h.paths⟩

theorem Machine.setup_iff (h : Machine j w prog x) :
    Setup (indexed j files p) w prog x ↔
    ProofInbox.load (observations j.input.env) j.input.path = some files ∧ ProofGate.plan true files = some p := by
  refine ⟨fun setup => ⟨setup.origin.loaded, ProofGate.plan_iff.mpr setup.origin.source⟩,?_⟩
  rintro ⟨loaded,ok⟩
  exact ⟨⟨h.verified,h.mount,loaded,ProofGate.plan_iff.mp ok⟩,h.stack,h.deep,h.isolated,h.args,h.paths⟩

/-- The loaded closure, source plan and positive instruction threshold are
unique. No uniqueness of the external log or filesystem environment follows. -/
theorem Machine.indices {gs q u} (h : Machine j w prog x)
    (a : Setup (indexed j files p) w prog x) (m : Measurement (indexed j files p) r)
    (b : Setup (indexed j gs q) w prog x) (n : Measurement (indexed j gs q) u) :
    files = gs ∧ p = q ∧ r = u := by
  obtain ⟨f,s⟩ := h.setup_iff.mp a
  obtain ⟨g,t⟩ := h.setup_iff.mp b
  cases Option.some.inj (f.symm.trans g)
  cases Option.some.inj (s.symm.trans t)
  exact ⟨rfl,rfl,(m.eq n.at_count).1⟩

/-- The first two cases actually reach exit(1), not an absent measurement. -/
structure EarlyReport (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  rejected : Rejected j w prog x final k logs
  status : (final.reg .rdi).toNat = 1
  text : logs.map HostPort.Log.text = [errorBytes (k.result 75),[10]]
  no_write : k.packets = [] ∧ (k.issued ++ logs).map Event.command = [23,3,3]
  no_proof : ∀ ev ∈ k.calls, ev.command ≠ 21 ∧ ev.command ≠ 37 ∧ (ev.command = 20 → ev.before 50000 ≤ 2)

theorem FailureHistory.report (h : FailureHistory j w prog x final k logs) :
    EarlyReport j w prog x final k logs := by
  obtain ⟨_,nil,order,no,_⟩ := h.run.no_publish
  exact ⟨h.run,h.run.exit.2.2.1,h.run.diagnostic_bytes,⟨nil,order⟩,no⟩

/-- Index by the two actual partial functions. The branches are disjoint at
this boundary. A complete command can still reject at a *later* point.
An incomplete audit gives only the prefix to the proof request. -/
inductive Process (j : Build) (w : Window) (prog : Bytes) (x : State) :
    Option Files → Option ProofSource.Plan → Prop where
  | read {final : State} {k : Transfer} {logs : List Event} : LoadRefusal j w prog x final k logs → EarlyReport j w prog x final k logs →
      (k.calls.map Event.command).count 16 = 0 →
      ((21 ≤ k.result 75 ∧ k.result 75 ≤ 27) ∨ k.result 75 = 64) → Process j w prog x none none
  | module {final : State} {k : Transfer} {logs : List Event} {files : Files}
      {imp root : Cells} {r : Invocation} : Normalizer j w prog x files imp root →
      Normalize.Measured j.seed files imp root r →
      MeasuredRefusal j w prog x final k logs files imp root r.count r →
      EarlyReport j w prog x final k logs → (k.calls.map Event.command).count 16 = 1 →
      (let code := (view r.window r.final).mem 524286
       1 ≤ code ∧ code ≤ 5 ∧ k.result 75 = 27 + code ∧ k.result (16777216+524287) = 0) →
      Process j w prog x (some files) none
  | planned {files : Files} {p : ProofSource.Plan} {r : Invocation} : Setup (indexed j files p) w prog x → Measurement (indexed j files p) r →
      Normalizer j w prog x files p.source.sections.1 p.source.sections.2 →
      ModuleGuest.Native j.seed r.window r.initial r.final p →
      (Incomplete (indexed j files p) w prog x ∨
       ∃ final k logs, Completed.{v} (indexed j files p) w prog x final k logs) →
      Process j w prog x (some files) (some p)

theorem Machine.partition (h : Machine j w prog x) :
    Process.{v} j w prog x (ProofInbox.load (observations j.input.env) j.input.path) (admission j.input) := by
  unfold admission
  cases l : ProofInbox.load (observations j.input.env) j.input.path with
  | none =>
    obtain ⟨_,_,_,bad⟩ := h.load_failure.mp l
    exact .read bad bad.toFailureHistory.report bad.before_normalizer bad.cause.range
  | some files =>
    rw [Option.bind_some]
    cases ok : ProofGate.plan true files with
    | none =>
      obtain ⟨_,_,res⟩ := loaded_resolves l
      obtain ⟨_,m⟩ := Normalize.total h.verified res
      obtain ⟨_,_,_,bad⟩ := (h.no_plan l m).mp ok
      obtain ⟨lo,hi,diag,size,_⟩ := bad.exact h
      exact .module (h.normalizer l res) m bad bad.toFailureHistory.report bad.counts.2.1
        ⟨lo,hi,diag,size⟩
    | some p =>
      have setup := (h.setup_iff (files := files) (p := p)).mpr ⟨l,ok⟩
      obtain ⟨_,m⟩ := setup.measured
      exact .planned setup m (h.normalizer l m.resolved) (m.split.accept _ ok) setup.process

end FormLang.Stage2.LinuxStart
