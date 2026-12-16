import FormLang.Stage2.ProofVectorLinux

/-! Launch the vector branch from the same path service as scalar Sys.
Neither a proof transcript nor an ELF nor a reservation image participates
in mode selection. A failed vector launch alone does not rule out scalar
selection. The two successful launches are mutually exclusive. -/
namespace FormLang.Stage2.ProofGate.Vector
open Artifact (Bytes)
open ProofInbox
open NamedVector (Program)
open ProofSource (Plan)
open Scalar (Host)

variable {b : Host} {files : Files} {q : Plan} {p : Program}
  {ws cs : List Nat} {t : Transcript} {bs seed : Bytes} {obs : Observations} {path : Path}

def launch (seed : Bytes) (obs : Observations) (path : Path) : Option (Files × List Nat × List Nat) := do
  if !LinuxSeed.verify seed then none else
  let fs ← load obs path
  let q ← plan true fs
  if q.source.language != 2 then none else
  return (fs,← NamedVector.translate q.source.program)

theorem launch_iff : launch seed obs path = some (files,ws,cs) ↔
    LinuxSeed.verify seed = true ∧ load obs path = some files ∧
      ∃ q p, ProofVector.Source files q p ∧ ws = p.records ∧ cs = p.text := by
  constructor
  · intro started
    unfold launch at started
    split at started
    · cases started
    rename_i yes
    obtain ⟨fs,reads,q,planned,rest⟩ := Option.bind_eq_some_iff.mp started |>.imp fun _ h =>
      And.intro h.1 (Option.bind_eq_some_iff.mp h.2)
    split at rest
    · cases rest
    rename_i named
    obtain ⟨⟨w,x⟩,got,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    obtain ⟨p,admitted,rfl,rfl⟩ := NamedVector.translate_iff.mp got
    exact ⟨by simpa using yes,reads,q,p,⟨plan_iff.mp planned,by simpa using named,admitted⟩,rfl,rfl⟩
  · rintro ⟨ok,got,q,p,src,rfl,rfl⟩
    simp [launch,ok,got,plan_iff.mpr src.source,src.named,src.admitted.published]

theorem exclusive (src : ProofVector.Source files q p) (reads : load obs path = some files) :
    ProofGate.launch seed obs path = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  rintro ⟨fs,text⟩ started
  obtain ⟨_,got,_,plan,selection⟩ := ProofGate.launch_iff.mp started
  cases Option.some.inj (reads.symm.trans got)
  exact selection.disjoint_vector plan src

abbrev observed (b : Host) := observations b.reads.env
abbrev attempt (b : Host) := launch b.seed (observed b) b.reads.path

structure Read (b : Host) (files : Files) : Prop where
  verified : LinuxSeed.verify b.seed = true
  loaded : load (observed b) b.reads.path = some files
  ideal : load (regular b.world) b.reads.path = some files
  ready : PacketsReady b.reads b.world
  commands : Metadata.Inputs.Exact b.seed b.reads b.world
  closure : ∃ r, ReadEnv.UnpackedClosure b.seed b.reads.env b.world b.reads.path files r
  names : NamedClosure b.seed b.reads b.world files

theorem read (mount : Mounted b.seed b.reads b.target.store b.root)
    (got : load (observed b) b.reads.path = some files) : Read b files := by
  have exact := Metadata.Inputs.unpack_exact mount.verified mount.honest mount.maps
  have seen := exact.toUnpackExact.closure got
  obtain ⟨ideal,ready⟩ := exact.load_iff.mp ⟨got,seen⟩
  refine ⟨mount.verified,got,ideal,ready,exact,seen,?_⟩
  intro r valid prior f later pos
  obtain ⟨_,c⟩ := seen
  cases Option.some.inj ((rootName_iff.mpr valid).symm.trans (rootName_iff.mpr c.valid))
  exact ⟨(InputPayload.of_transport (c.position _ _ _ pos)).named mount.verified mount.pages,
    (read_position got valid pos).2.1.valid.2.no_nul⟩

theorem started_iff (mount : Mounted b.seed b.reads b.target.store b.root) :
    attempt b = some (files,ws,cs) ↔
      launch b.seed (regular b.world) b.reads.path = some (files,ws,cs) ∧ PacketsReady b.reads b.world := by
  rw [attempt,launch_iff,launch_iff]
  constructor
  · rintro ⟨ok,got,src⟩
    have r := read mount got
    exact ⟨⟨ok,r.ideal,src⟩,r.ready⟩
  · rintro ⟨⟨ok,ideal,src⟩,ready⟩
    have exact := Metadata.Inputs.unpack_exact ok mount.honest mount.maps
    exact ⟨ok,(exact.load_iff.mpr ⟨ideal,ready⟩).1,src⟩

theorem Read.receipt (r : Read b files) (src : ProofVector.Source files q p) :
    receiptAny b.seed (regular b.world) b.reads.path t bs = true ↔
      ProofVector.verify files t bs = true := by
  rw [receiptAny,r.verified,r.ideal,Option.any_some,Bool.true_and,verifyAny_iff]
  apply or_iff_right_of_imp
  intro scalar
  obtain ⟨_,_,_,_,ok⟩ := verify_iff.mp scalar
  exact (ok.input.disjoint_vector ok.source src).elim

/-- The joint pre-dispatch failure rules out both independent verifiers.
It is not a claim that every *ideal* directory was also rejected. -/
theorem rejected (scalar : Blocked b.seed b.reads) (vec : attempt b = none) :
    ∀ t bs, receiptAny b.seed (observed b) b.reads.path t bs ≠ true := by
  intro tr file ok
  obtain ⟨seed,fs,got,pass⟩ := checksAny.mp ok
  rcases verifyAny_iff.mp pass with s|v
  · exact scalar.denied tr file (checks.mpr ⟨seed,_,got,s⟩)
  obtain ⟨q,p,src⟩ := ProofVector.source_of_verify v
  have yes : attempt b = some (fs,p.records,p.text) := launch_iff.mpr ⟨seed,got,q,p,src,rfl,rfl⟩
  cases vec.symm.trans yes

end FormLang.Stage2.ProofGate.Vector
