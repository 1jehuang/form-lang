import FormLang.Stage2.ProofPathCleanup

/-! The local filesystem transition. A stable parent is selected by the
actual directory bytes. Use atomic local rename, an initially empty inode
on successful exclusive creation and zero-return unlink semantics. Assume
no other writers, ambiguous completions, or crashes. This is a byte-name
model, not a proof of a kernel or resolver. In particular a failed unlink
need not remove a newly created private file. -/
namespace FormLang.Stage2.ProofGate.Egress
open Artifact (Bytes)
open NativeFileProtocol (Identity)
open LinuxMetadata (Plan Cursor Opened Returned Release)
open LinuxPath
open HostPath (Parts key stageName)
open HostFile (Request Directory)

structure Store where
  pin : Bytes → Identity
  files : HostPath.Files

def Store.dir (fs : Store) (s : Parts) : Directory := fun k => fs.files (fs.pin s.parent) (k.map Char.toUInt8)

theorem Store.lookup (fs : Store) (s b) : fs.dir s (key b) = fs.files (fs.pin s.parent) b := by
  rw [Store.dir,HostPath.key_bytes]

variable {g : Buffer} {m : Nat → Nat} {n ptr : Nat} {bs seed : Bytes} {s : Parts}
  {p : Plan} {v : Cursor} {fs : Store} {r : Request} {o : HostFile.Write}
  {we pe : Option (Fin 4095)} {ok : Bool} {reached : Option (Opened p × Cursor)}
  {out : Bool × Directory}

abbrev sibling (g : Buffer) (p : Plan) (s : Parts) := stageName s.name (random g.layout p.random.x)

/-- The sibling is moved on successful rename, removed only on a reached
successful unlink, and otherwise left as created. Before the descriptor
stat failure branch there has been no write. -/
def residue {p : Plan} (reached : Option (Opened p × Cursor)) (size : Nat) (ok : Bool)
    (o : HostFile.Write) (old : Option Bytes) : Option Bytes :=
  if Created p then
    if ok then none else
    if Unlink reached size (size/8) ∧ p.unlink.x.r 0 = 0 then none
    else some (if reached.isSome then o.stage.contents else [])
  else old

/-- Keep HostPath.publish on all public entries. Correct its single
private slot from the actual packet path, including the created-but-
never-written case. In particular the old cleanupOK bit is not trusted. -/
def Store.after (fs : Store) (g : Buffer) (m : Nat → Nat) (ptr : Nat) (s : Parts)
    {p : Plan} (reached : Option (Opened p × Cursor)) (o : HostFile.Write)
    (we pe : Option (Fin 4095)) (r : Request) : Bool × HostPath.Files :=
  let a := input g m ptr
  let u := project (request g p s r) reached o we pe
  let ans := HostPath.publish a fs.pin fs.files (random g.layout p.random.x) u.io
  let id := fs.pin s.parent
  let tmp := sibling g p s
  (ans.1, fun j k => if j = id ∧ k = tmp then
     residue reached (a 50003) ans.1 o (fs.files id tmp) else ans.2 j k)

abbrev projected (fs : Store) (g : Buffer) (s : Parts) {p : Plan} (reached : Option (Opened p × Cursor))
    (o : HostFile.Write) (we pe : Option (Fin 4095)) (r : Request) (bs : Bytes) :=
  stage (fs.dir s) (project (request g p s r) reached o we pe) bs

/-- Independent of publication: every policy/ref pair survives the
projection unchanged. -/
theorem guards (g s) (reached : Option (Opened p × Cursor)) (o we pe r) :
    let u := project (request g p s r) reached o we pe
    u.name = key s.name ∧ u.suffix = key (HostPath.hex (random g.layout p.random.x)) ∧
    u.check = r.check ∧ u.ref = r.ref := by
  cases reached <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem status_eq (cand : HostFile.candidate m n = some bs)
    (ready : HostPath.prepare (input g m ptr) = some (s,bs)) (check : r.check bs = true)
    (ref : HostFile.referenceOK r.ref bs = true) :
    (fs.after g m ptr s reached o we pe r).1 = (projected fs g s reached o we pe r bs).1 := by
  obtain ⟨a,b,c,d⟩ := guards g s reached o we pe r
  simp only [Store.after,HostPath.publish,ready,random_length,ite_true,
    (payload cand g ptr).2.2,projected,stage,a,b,c,d,check,ref,Bool.and_self]
  rfl

/-- Exact public installation and all private outcomes in a single
pinned parent. A successful publication does not imply successful release. -/
structure Effect (fs : Store) (g : Buffer) (s : Parts) {p : Plan} (reached : Option (Opened p × Cursor))
    (o : HostFile.Write) (bs : Bytes) (ok : Bool) (after : Bool × HostPath.Files) : Prop where
  status : after.1 = ok
  target : after.2 (fs.pin s.parent) s.name = if ok then some bs else fs.files (fs.pin s.parent) s.name
  other : ∀ j k, (j = fs.pin s.parent → k ≠ s.name ∧ k ≠ sibling g p s) → after.2 j k = fs.files j k
  privateEntry : after.2 (fs.pin s.parent) (sibling g p s) =
    residue reached bs.length ok o (fs.files (fs.pin s.parent) (sibling g p s))
  fresh : Created p → fs.files (fs.pin s.parent) (sibling g p s) = none
  success : ok = true → Created p ∧ o.stage.contents = bs ∧ Renamed p
  unlink : ok = false → Unlink reached bs.length (bs.length/8) →
    ∃ x, Removal g.layout p x (p.directory.x.r 0) s.name

theorem Run.effect (h : Run seed g m ptr s bs p (fs.dir s) r o v reached ok
    (projected fs g s reached o we pe r bs)) (cand : HostFile.candidate m n = some bs)
    (check : r.check bs = true) (ref : HostFile.referenceOK r.ref bs = true) :
    Effect fs g s reached o bs ok (fs.after g m ptr s reached o we pe r) := by
  obtain ⟨_,_,pack,data⟩ := h.data
  have ready := pack.prepared data
  have good := HostPath.prepare_exact.mp ready
  have value := (status_eq cand ready check ref).trans h.result.value
  have raw := (HostPath.publish_exact good fs.pin fs.files (random g.layout p.random.x)
    (project (request g p s r) reached o we pe).io).2
  refine ⟨value,?_,?_,?_,?_,?_,?_⟩
  · rw [←value]
    have ne : s.name ≠ sibling g p s := Ne.symm (HostPath.stageName_ne _ _)
    simp only [Store.after,true_and,ite_eq_right ne]
    exact raw
  · intro j k off
    have ne : ¬(j = fs.pin s.parent ∧ k = sibling g p s) := fun e => (off e.1).2 e.2
    simp only [Store.after,ite_eq_right ne]
    exact HostPath.publish_frame good off
  · rw [←value,good.length]
    simp only [Store.after,true_and,ite_true]
  · intro made
    rw [←fs.lookup s]
    exact h.fresh made
  · intro yes
    refine ⟨?_,h.result.installed yes⟩
    have trace := h.trace
    cases reached with
    | none => exact absurd (yes.symm.trans trace.2) (by decide)
    | some pair => exact created (a := pair.1) trace.1
  · intro no del
    exact removal (no ▸ h.sites) (no ▸ h.trace) (candidate_span cand).2.2.2.2 del

variable {after : Bool × HostPath.Files}

theorem Effect.moved (h : Effect fs g s reached o bs true after) :
    after.2 (fs.pin s.parent) s.name = some bs ∧
    after.2 (fs.pin s.parent) (sibling g p s) = none := by
  exact ⟨h.target,by rw [h.privateEntry,residue,ite_eq_left (h.success rfl).1,ite_eq_left rfl]⟩

/-- Complete failure split. A zero unlink reply from a slot that was
never reached is immaterial. The failure result alone does not imply that
the private name was absent, empty or removed. -/
theorem Effect.failed (h : Effect fs g s reached o bs false after) :
    let id := fs.pin s.parent
    let tmp := sibling g p s
    after.2 id s.name = fs.files id s.name ∧
    (¬Created p → after.2 = fs.files) ∧
    (Created p → fs.files id tmp = none ∧
      (after.2 id tmp = none ↔ Unlink reached bs.length (bs.length/8) ∧ p.unlink.x.r 0 = 0) ∧
      (after.2 id tmp = some (if reached.isSome then o.stage.contents else []) ↔
        ¬Unlink reached bs.length (bs.length/8) ∨ p.unlink.x.r 0 ≠ 0)) := by
  dsimp only
  refine ⟨h.target,?_,?_⟩
  · intro notMade
    funext j k
    by_cases eq : j = fs.pin s.parent
    · subst j
      by_cases dest : k = s.name
      · subst k; exact h.target
      by_cases priv : k = sibling g p s
      · subst k; rw [h.privateEntry,residue,ite_eq_right notMade]
      exact h.other _ _ fun _ => ⟨dest,priv⟩
    exact h.other _ _ fun e => False.elim (eq e)
  · intro made
    refine ⟨h.fresh made,?_⟩
    rw [h.privateEntry,residue,ite_eq_left made]
    simp only [Bool.false_eq_true,ite_false]
    by_cases called : Unlink reached bs.length (bs.length/8)
    · by_cases ret : p.unlink.x.r 0 = 0 <;> simp [called,ret]
    · simp [called]

end FormLang.Stage2.ProofGate.Egress
