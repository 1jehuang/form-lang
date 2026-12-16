import FormLang.Stage2.ProofStable

/-! A converse to the scalar receipt theorem. The checked host model does
not take an ELF, an AST or a claimed verdict. It attempts path resolution
and scalar selection and uses the compiler's post-monitor RAM. We derive
its complete directory result from the receipt and the file service.

This is a composition of the independent checker and the live RV64 compiler,
not a proof of the Linux control program. A failed seed comparison here
prevents dispatch: this is an auditor's guard, not self-authentication. -/
namespace FormLang.Stage2.ProofGate
open Backend.Rv64 Isa NativeBootstrap NativeTrapRun NativePhysical ProofSource
open HostFile (Directory Request)
open ProofInbox (Observations Path)

variable {seed bytes : Artifact.Bytes} {obs : Observations} {path : Path}
  {files : Files} {p : Plan} {cs : List Nat} {t : Transcript} {dir : Directory} {req : Request}
  {cells : Nat → Nat} {ast : Stmt} {xs : List RInstr}

def launch (seed : Artifact.Bytes) (obs : Observations) (path : Path) : Option (Files × List Nat) := do
  if !LinuxSeed.verify seed then none else
  let fs ← ProofInbox.load obs path
  let q ← plan true fs
  return (fs, ← select q)

theorem launch_iff : launch seed obs path = some (files,cs) ↔
    LinuxSeed.verify seed = true ∧ ProofInbox.load obs path = some files ∧
      ∃ p, From true files p ∧ Selected p cs := by
  simp only [launch, Bool.not_eq_true', ← plan_iff, ← select_iff]
  cases LinuxSeed.verify seed <;> simp [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,got,q,src,chosen,rfl⟩; exact ⟨got,q,src,chosen⟩
  · rintro ⟨got,q,src,chosen⟩; exact ⟨_,got,q,src,chosen,rfl⟩

private def dispatch (job : Option (Files × List Nat)) (cells : Nat → Nat)
    (t : Transcript) (dir : Directory) (req : Request) : Bool × Directory :=
  match job with
  | none => (false,dir)
  | some (fs,src) => publish true fs t dir req cells src.length

/-- Exact execution of the pure checks *on the stopped RAM*, not on
recomputed ELF bytes. No path or proof failure calls the file service. -/
def attempt (seed : Artifact.Bytes) (obs : Observations) (path : Path) (cells : Nat → Nat)
    (t : Transcript) (dir : Directory) (req : Request) : Bool × Directory :=
  dispatch (launch seed obs path) cells t dir req

theorem attempted (started : launch seed obs path = some (files,cs)) :
    attempt seed obs path cells t dir req = publish true files t dir req cells cs.length :=
  congrArg (fun job => dispatch job cells t dir req) started

/-- File-service action on the one complete candidate. A service failure
can leave a sibling, so compare the *entire* directory, not just success. -/
def stage (dir : Directory) (req : Request) (bytes : Artifact.Bytes) : Bool × Directory :=
  if req.check bytes && HostFile.referenceOK req.ref bytes then
    HostFile.publish dir req.name req.suffix .regular bytes req.io
  else (false,dir)

theorem stage_iff : (stage dir req bytes).1 = true ↔ HostFile.Accepted dir req bytes := by
  unfold stage HostFile.Accepted
  split
  · rename_i h
    rw [(HostFile.publish_exact ..).1]
    simp only [(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2,true_and]
  · rename_i h
    exact iff_of_false (by simp) fun g => h (Bool.and_eq_true_iff.mpr ⟨g.1,g.2.1⟩)

theorem stage_entry : (stage dir req bytes).2 req.name =
    if (stage dir req bytes).1 then some bytes else dir req.name := by
  unfold stage
  split
  · exact (HostFile.publish_exact ..).2
  · rfl

structure Exact (seed : Artifact.Bytes) (obs : Observations) (path : Path) (cells : Nat → Nat) : Prop where
  denied : ∀ t dir req, (∀ bs, receipt seed obs path t bs ≠ true) →
    attempt seed obs path cells t dir req = (false,dir)
  granted : ∀ t dir req bs, receipt seed obs path t bs = true →
    attempt seed obs path cells t dir req = stage dir req bs

/-- Receipt rejection preserves even scratch entries. Service failure
preserves the destination. A reported success authenticates the exact
retrieved bytes, not merely some possibly different receipt. -/
theorem Exact.result (h : Exact seed obs path cells) (t : Transcript) (d : Directory) (r : Request) :
    let out := attempt seed obs path cells t d r
    (out.1 = false → out.2 r.name = d r.name) ∧
    (out.1 = true ↔ ∃ bs, receipt seed obs path t bs = true ∧ HostFile.Accepted d r bs ∧
      out.2 r.name = some bs) := by
  dsimp only
  constructor
  · intro no
    by_cases yes : ∃ bs, receipt seed obs path t bs = true
    · obtain ⟨bs,ok⟩ := yes
      rw [h.granted t d r bs ok] at no ⊢
      rw [stage_entry,no]; rfl
    · rw [h.denied t d r (not_exists.mp yes)]
  constructor
  · intro yes
    by_cases found : ∃ bs, receipt seed obs path t bs = true
    · obtain ⟨bs,ok⟩ := found
      rw [h.granted t d r bs ok] at yes ⊢
      exact ⟨bs,ok,stage_iff.mp yes,stage_entry.trans (ite_eq_left yes)⟩
    · rw [h.denied t d r (not_exists.mp found)] at yes
      contradiction
  · rintro ⟨bs,ok,accepted,_⟩
    rw [h.granted t d r bs ok]
    exact stage_iff.mpr accepted

theorem receipt_launch (pass : receipt seed obs path t bytes = true) :
    ∃ fs cs, launch seed obs path = some (fs,cs) ∧
      ∃ p ast xs, Verified fs t bytes p cs ast xs := by
  obtain ⟨valid,fs,reads,ok⟩ := checks.mp pass
  obtain ⟨p,cs,ast,xs,h⟩ := verify_iff.mp ok
  exact ⟨fs,cs,launch_iff.mpr ⟨valid,reads,p,h.source,h.input⟩,p,ast,xs,h⟩

theorem no_launch (bad : launch seed obs path = none) (cells : Nat → Nat) :
    Exact seed obs path cells := by
  constructor
  · intro t d r _
    exact congrArg (fun job => dispatch job cells t d r) bad
  intro t d r bs pass
  obtain ⟨_,_,launch',_⟩ := receipt_launch pass
  cases bad.symm.trans launch'

/-- Characterize receipts without re-running any parser on an unrelated
list of files. The *actual selected* plan and instruction stream are unique. -/
theorem receipt_at (started : launch seed obs path = some (files,cs))
    (src : From true files p) (input : Selected p cs) (parsed : Front.parse cs = some ast)
    (fit : Validated.WordsFit cs) (lower : lowerA (compile ast) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    receipt seed obs path t bytes = true ↔
      Passed true p (expected p ast xs) t ∧ (compilerImage xs).data.toList = bytes := by
  obtain ⟨valid,reads,_⟩ := launch_iff.mp started
  constructor
  · intro pass
    obtain ⟨_,_,read,spec⟩ := checks.mp pass
    cases Option.some.inj (reads.symm.trans read)
    obtain ⟨_,_,_,_,h⟩ := verify_iff.mp spec
    cases src.unique h.source
    cases input.unique h.input
    cases Option.some.inj (parsed.symm.trans h.parsed)
    cases Except.ok.inj (lower.symm.trans h.lower)
    exact ⟨h.passed,h.exact⟩
  · rintro ⟨ok,rfl⟩
    exact checks.mpr ⟨valid,files,reads,verify_iff.mpr
      ⟨p,cs,ast,xs,src,input,fit,parsed,lower,size,ok,rfl⟩⟩

/-- The cut after a successful compile is independent of the CPU that executed it. -/
theorem Exact.compiled (started : launch seed obs path = some (files,cs))
    (src : From true files p) (input : Selected p cs) (parsed : Front.parse cs = some ast)
    (fit : Validated.WordsFit cs) (lower : lowerA (compile ast) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000)
    (post : ∀ t dir req, Outcome true files p ast xs cells cs.length t dir req) :
    Exact seed obs path cells := by
  constructor
  · intro t dir req bad
    apply (attempted started).trans
    apply (post t dir req).denied
    exact fun pass => bad _ ((receipt_at started src input parsed fit lower size).mpr ⟨pass,rfl⟩)
  · intro t dir req bs pass
    obtain ⟨ok,rfl⟩ := (receipt_at started src input parsed fit lower size).mp pass
    have checked := check_iff.mpr ok
    rw [←(post t dir req).same] at checked
    apply (attempted started).trans
    simp only [publish,plan_iff.mpr src,checked,ite_true,HostFile.install,
      (post t dir req).candidate,stage]

theorem reject_receipt (started : launch seed obs path = some (files,cs))
    (bad : ¬Admitted cs) : receipt seed obs path t bytes ≠ true := by
  intro pass
  obtain ⟨_,_,called,_,_,_,ok⟩ := receipt_launch pass
  cases Option.some.inj (started.symm.trans called)
  exact bad ⟨by rw [ok.parsed]; rfl,ok.fit⟩

/-- Identical receipts imply identical effects on *all* names, not only
when the service succeeds. Post-monitor RAM contents may otherwise differ. -/
theorem Exact.agree {other} (a : Exact seed obs path cells) (b : Exact seed obs path other) :
    attempt seed obs path cells t dir req = attempt seed obs path other t dir req := by
  by_cases existsReceipt : ∃ file, receipt seed obs path t file = true
  · obtain ⟨file,yes⟩ := existsReceipt
    rw [a.granted _ _ _ _ yes,b.granted _ _ _ _ yes]
  · have no := not_exists.mp existsReceipt
    rw [a.denied _ _ _ no,b.denied _ _ _ no]

/-- Any returning frontend rejection that cleared the form cursor must
also reject stale transcripts, even if a different backend last wrote RAM. -/
theorem Exact.cleared (started : launch seed obs path = some (files,cs))
    (bad : ¬Admitted cs) (zero : cells LENW = 0) : Exact seed obs path cells := by
  exact ⟨fun _ _ _ _ => (attempted started).trans (ProofGate.cleared zero),
    fun _ _ _ _ yes => (reject_receipt started bad yes).elim⟩

/-- The remaining compiler-side condition is *only* on raw Sys programs
accepted at the scalar frontend. Raw Sys syntax errors, unrepresentable
numerals, all named selections and failures before dispatch need no premise.
No proof, publication, device result or compiler run is assumed. -/
def Ordinary (seed : Artifact.Bytes) (obs : Observations) (path : Path) : Prop :=
  ∀ ⦃files cs p ast⦄, launch seed obs path = some (files,cs) → From true files p →
    p.source.language = 1 → Front.parse cs = some ast → Validated.WordsFit cs →
    ∃ xs, lowerA (compile ast) = .ok xs ∧ xs.length * 4 ≤ 0xec000

theorem Ordinary.lowered (domain : Ordinary seed obs path)
    (started : launch seed obs path = some (files,cs)) (src : From true files p)
    (input : Selected p cs) (parsed : Front.parse cs = some ast) (fit : Validated.WordsFit cs) :
    ∃ xs, lowerA (compile ast) = .ok xs ∧ xs.length * 4 ≤ 0xec000 := by
  cases input with
  | sys lang _ => exact domain started src lang parsed fit
  | @named q code _ _ valid _ =>
    cases Option.some.inj ((NamedScalar.parse_sysA code).symm.trans parsed)
    obtain ⟨xs,lower,_,size⟩ := NamedControl.native_bound valid
    exact ⟨xs,lower,size⟩

/-- The compiler is dispatched before the evidence and the output request
are supplied. The two cursors are cleared on frontend rejection. -/
def Machine (seed : Artifact.Bytes) (hw : World) (counter : Nat) (cs : List Nat)
    (cells : Nat → Nat) : Prop :=
  ∃ data img v n b final, LinuxSeed.extract seed 7 = some seedCode ∧
    Artifact.codes data = cs ∧ CompilerRun img data v n ∧
    Live hw (elf img).data.toList cs (snapshot (Artifact.framed data)) counter 5554 n v b final ∧
    cells = ramCells final ∧ (¬Admitted cs → cells LENW = 0 ∧ cells (NativeElf.base-1) = 0)

/-- No accepted transcript or successful OS result is needed to run the
compiler. The same physical result serves all subsequent attempted proofs
and all directory states, including a denied proof after a successful one. -/
theorem launch_exact {hw : World} (domain : Ordinary seed obs path)
    (started : launch seed obs path = some (files,cs)) (counter : Nat) (allowed : Reliable hw) :
    ∃ cells, Machine seed hw counter cs cells ∧ Exact seed obs path cells ∧
      ∀ t bytes, receipt seed obs path t bytes = true →
        NativeFileProtocol.extract cells cs.length = some bytes ∧
        ∃ p ast xs, Verified files t bytes p cs ast xs ∧ Application ast bytes ∧ Runnable ast bytes ∧
          ∀ d r, Outcome true files p ast xs cells cs.length t d r := by
  obtain ⟨valid,_,p,src,input⟩ := launch_iff.mp started
  have slot := (LinuxSeed.verified_programs valid).1
  by_cases accepts : Admitted cs
  · obtain ⟨ast,parsed⟩ := Option.isSome_iff_exists.mp accepts.1
    obtain ⟨xs,lower,size⟩ := domain.lowered started src input parsed accepts.2
    obtain ⟨data,img,v,n,b,final,codes,run,live,_,extracted,post⟩ :=
      execute src input parsed accepts.2 lower size counter allowed
    refine ⟨_,⟨data,img,v,n,b,final,slot,codes,run,live,rfl,fun no => (no accepts).elim⟩,
      Exact.compiled started src input parsed accepts.2 lower size post,?_⟩
    intro t bytes pass
    obtain ⟨ok,rfl⟩ := (receipt_at started src input parsed accepts.2 lower size).mp pass
    have app := application_correct lower size
    exact ⟨extracted,p,ast,xs,⟨src,input,accepts.2,parsed,lower,size,ok,rfl⟩,app,
      app.live (image_fits size),post t⟩
  · obtain ⟨data,img,v,n,b,final,codes,run,live,zero,cleared,_⟩ := reject src input accepts counter allowed
    refine ⟨_,⟨data,img,v,n,b,final,slot,codes,run,live,rfl,fun _ => ⟨zero,cleared⟩⟩,
      Exact.cleared started accepts zero,?_⟩
    exact fun _ _ pass => (reject_receipt started accepts pass).elim

/-- A malformed seed, unresolvable input, absent executable, bad plan or
failed scalar selection cannot trigger staging, even with arbitrary stale
RAM. Otherwise we construct the one live compiler execution. -/
theorem hosted {hw : World} (domain : Ordinary seed obs path) (counter : Nat) (allowed : Reliable hw) :
    (launch seed obs path = none ∧ ∀ cells, Exact seed obs path cells) ∨
    ∃ fs cs cells, launch seed obs path = some (fs,cs) ∧ Machine seed hw counter cs cells ∧
      Exact seed obs path cells := by
  cases started : launch seed obs path with
  | none => exact .inl ⟨rfl,no_launch started⟩
  | some job =>
    obtain ⟨fs,cs⟩ := job
    obtain ⟨cells,run,post,_⟩ := launch_exact domain started counter allowed
    exact .inr ⟨fs,cs,cells,rfl,run,post⟩

end FormLang.Stage2.ProofGate
