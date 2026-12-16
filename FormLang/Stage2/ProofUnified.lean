import FormLang.Stage2.ProofUnifiedReceipt

/-! The two existing host actions on a live compiler's RAM. No assumed
compiler output, proof status, successful OS request or second mode bit.
`Reliable` is the compiler machine contract, not an execution proof of
the Linux CLI, vector host control, or guest proof and assembly routines.
The vector application's correctness starts at mixed payload entry. -/
namespace FormLang.Stage2.ProofGate
open NativeBootstrap NativeTrapRun
open Artifact (Bytes)
open ProofInbox (Observations Path)
open HostFile (Directory Request)

variable {files : Files} {seed seed' bs other : Bytes} {obs obs' : Observations}
  {path : Path} {t u : Transcript} {d d' : Directory} {r r' : Request}
  {act act' : Transcript → Directory → Request → Bool × Directory}

/-- Even with arbitrary stale RAM one of the two actions must always
leave the entire directory untouched. `attempt` includes scalar selection,
unlike the unguarded scalar post-compiler cut `publish`. -/
theorem install_exclusive (reads : ProofInbox.load obs path = some files) :
    (∀ cells t d r, attempt seed obs path cells t d r = (false,d)) ∨
    (∀ cells t d r, ProofVector.publish files cells t d r = (false,d)) := by
  cases started : launch seed obs path with
  | none =>
    left
    intro cells t d r
    rw [attempt,started]; rfl
  | some job =>
    obtain ⟨fs,cs⟩ := job
    obtain ⟨_,same,p,src,input⟩ := launch_iff.mp started
    cases Option.some.inj (reads.symm.trans same)
    right
    intro cells t d r
    rw [ProofVector.publish,plan_iff.mpr src,Option.bind_eq_bind,Option.bind_some]
    by_cases named : p.source.language = 2
    · have stop : NamedVector.translate p.source.program = none := by
        apply NamedVector.translate_reject.mpr
        rintro ⟨v,h⟩
        exact input.disjoint_vector src (v := v) ⟨src,named,h⟩
      rw [ite_eq_right (fun h => h named),stop]; rfl
    · rw [ite_eq_left named]

/-- The same stopped RAM serves all future proof attempts and file requests.
This specifies the *whole* directory, including any partial service effects. -/
def ServesAny (seed : Bytes) (obs : Observations) (path : Path) (bs : Bytes)
    (act : Transcript → Directory → Request → Bool × Directory) : Prop :=
  ∀ t d r, act t d r = if receiptAny seed obs path t bs then stage d r bs else (false,d)

theorem ServesAny.success (h : ServesAny seed obs path bs act) :
    (act t d r).1 = true ↔ receiptAny seed obs path t bs = true ∧ HostFile.Accepted d r bs := by
  rw [h]; split <;> simp_all only [stage_iff,true_and,false_and,reduceCtorEq]

theorem ServesAny.entry (h : ServesAny seed obs path bs act) :
    (act t d r).2 r.name = if (act t d r).1 then some bs else d r.name := by
  rw [h]; split
  · exact stage_entry
  · rfl

private theorem Exact.servesAny {cells} (h : Exact seed obs path cells)
    (pass : receipt seed obs path t bs = true) :
    ServesAny seed obs path bs (attempt seed obs path cells) := by
  obtain ⟨_,fs,reads,scalar⟩ := checks.mp pass
  intro u d r
  have no : ProofVector.verify fs u bs = false := Bool.eq_false_iff.mpr (verify_disjoint scalar)
  have eq : receiptAny seed obs path u bs = receipt seed obs path u bs := by
    simp only [receiptAny,receipt,reads,Option.any_some,verifyAny,no,Bool.or_false]
  rw [eq]
  split
  · exact h.granted _ _ _ _ (by assumption)
  · rename_i bad
    apply h.denied
    intro other ok
    cases (receipt_unique pass ok).2
    exact bad ok

/-- For each independently accepted ELF, recover the seed's actual compiler
slot and a live run for every initial counter and allowed hardware world.
The file service sees exactly the accepted ELF. It is never asked to install
the unpatched scalar reservation image of a vector application. -/
theorem receiptAny_install {hw} (pass : receiptAny seed obs path t bs = true)
    (counter : Nat) (allowed : Reliable hw) :
    LinuxSeed.extract seed 7 = some seedCode ∧
    ∃ files, ProofInbox.load obs path = some files ∧
      ((∃ p cs ast xs cells, launch seed obs path = some (files,cs) ∧
          Verified files t bs p cs ast xs ∧ Machine seed hw counter cs cells ∧
          NativeFileProtocol.extract cells cs.length = some bs ∧ Application ast bs ∧ Runnable ast bs ∧
          ServesAny seed obs path bs (attempt seed obs path cells)) ∨
       (∃ q v m rows input image body, ProofVector.Scalar hw counter v m ∧
          ProofVector.Verified files t bs q v m rows input image body ∧
          ServesAny seed obs path bs (ProofVector.publish files m))) := by
  obtain ⟨valid,fs,reads,ok⟩ := checksAny.mp pass
  have slot := (LinuxSeed.verified_programs valid).1
  refine ⟨slot,fs,reads,?_⟩
  rcases verifyAny_exclusive ok with ⟨scalar,_⟩ | ⟨vector,no⟩
  · obtain ⟨p,cs,ast,xs,h⟩ := verify_iff.mp scalar
    have started := launch_iff.mpr ⟨valid,reads,p,h.source,h.input⟩
    obtain ⟨data,img,v,n,b,final,codes,run,live,_,extracted,post⟩ :=
      execute h.source h.input h.parsed h.fit h.lower h.size counter allowed
    have exactRun := Exact.compiled started h.source h.input h.parsed h.fit h.lower h.size post
    have app := application_correct h.lower h.size
    have consumer : Runnable ast (compilerImage xs).data.toList := app.live (image_fits h.size)
    rw [h.exact] at extracted app consumer
    refine .inl ⟨p,cs,ast,xs,ramCells final,started,h,?_,extracted,app,consumer,
      exactRun.servesAny (checks.mpr ⟨valid,fs,reads,scalar⟩)⟩
    exact ⟨data,img,v,n,b,final,slot,codes,run,live,rfl,
      fun bad => (bad ⟨by rw [h.parsed]; rfl,h.fit⟩).elim⟩
  · obtain ⟨_,_,_,_,_,_,_,run,h⟩ := ProofVector.verify_live vector counter allowed
    refine .inr ⟨_,_,_,_,_,_,_,run,h,?_⟩
    intro u d r
    rw [h.result.exact,receiptAny,valid,reads,Option.any_some,Bool.true_and,verifyAny,no,Bool.false_or]

/-- Compare two successful requests on the runs above. The counters, RAM,
proof attempts, descriptors, request names and output directories may all
differ. Equality is of the actual entries, not only candidate payloads. -/
theorem ServesAny.installed_unique {world next} (a : ServesAny seed obs path bs act)
    (b : ServesAny seed' obs' path other act') (one : ProofInbox.Stable obs world)
    (two : ProofInbox.Stable obs' next) (agree : ProofInbox.Agrees world next path)
    (x : (act t d r).1 = true) (y : (act' u d' r').1 = true) :
    seed = seed' ∧ t.Compatible u ∧ bs = other ∧
      (act t d r).2 r.name = some bs ∧ (act' u d' r').2 r'.name = some bs := by
  obtain ⟨same,rfl,compatible⟩ := receiptAny_stable_match (a.success.mp x).1 (b.success.mp y).1
    one two agree
  exact ⟨same,compatible,rfl,a.entry.trans (ite_eq_left x),b.entry.trans (ite_eq_left y)⟩

end FormLang.Stage2.ProofGate
