import FormLang.Stage2.ProofNames
import FormLang.Stage2.LogicSource

/-! Logic jobs from the module, not from an externally supplied AST.
The only additional inputs are word frames (e.g. from the RV64 parser).
We independently read the unexpanded claim and script and the exact two
expanded slices. A frame carries no trusted theorem, ID, label or verdict.
This is witness verification, not a refinement of the guest interner. -/
namespace FormLang.Stage2.ProofLogic
open ProofSource LogicCheck LogicLedger

-- Guess labels by walking the expected syntax and the published addresses
-- together. The checker, not this walk, validates tags, sharing and indices.
-- In particular, specialize every row from the *claimed* binder body.
private def children (w : Frame) (p : Nat) (f : Formula) : Certificate :=
  match triple w p, f with
  | some (_,a,b), .imp x y | some (_,a,b), .conj x y => [(a,x), (b,y)]
  | some (_,a,_), .indexed name _ => [(a,.atom name)]
  | some (_,t,n), .all body =>
    (List.range (min n w.length)).filterMap fun i =>
      (word w (t+i)).map fun q => (q,body.specialize (i+1))
  | _, _ => []

-- At most two edges per visited triple plus one per published table cell.
-- Keep just the first label at a shared address. An inconsistent later use
-- will fail nodeOK at its parent.
private def collect (w : Frame) : Nat → Certificate → Certificate → Certificate
  | _, [], done => done
  | 0, _, _ => []
  | fuel+1, (p,f) :: rest, done =>
    if (done.lookup p).isSome then collect w fuel rest done
    else collect w fuel (children w p f ++ rest) ((p,f) :: done)

def witness (w : Frame) (goal : Option Formula) : Certificate :=
  match w[1]?, goal with
  | some root, some f => collect w w.length [(root,f)] []
  | _, _ => []

structure Input where
  name : ProofJobs.Cells
  proof : Logic
  premises : List ProofJobs.Cells

def project (x : Bound) : Option Input :=
  match x.decl.rule with
  | .logic p => some ⟨x.decl.name,p,x.premises⟩
  | _ => none

def Input.id (a : Input) := LogicSource.ident a.name

def Input.ids (a : Input) := a.proof.uses.map LogicSource.ident

def Input.triples (a : Input) (own : List Nat) :=
  a.premises.flatMap (fun _ => LogicSource.encode .intro) ++ own

/-- At the actual staging bounds. Pointer offsets are in guest words.
All unused fields of tactic triples must also match the source parser.
Even unreachable cells must be transportable as unsigned RV64 words. -/
def Framed (w tactics : List Nat) : Prop :=
  (∀ x ∈ w, x < 2^64) ∧ 8 ≤ w.length ∧ w.length ≤ 1024578 ∧
  0 < w[0]?.getD 0 ∧ w[0]?.getD 0 ≤ 8192 ∧
  base + 2 + tactics.length ≤ w[1]?.getD 0 ∧ w[1]?.getD 0 + 3 ≤ base + w.length ∧
  tactics.length = 3 * w[0]?.getD 0 ∧ (w.drop 2).take tactics.length = tactics

instance (w t) : Decidable (Framed w t) := by unfold Framed; infer_instance

deriving instance DecidableEq for LogicLedger.Expr

/-- The logical obligation before ledger induction, with exact prefixes. -/
def Aligned (a : Input) (goal : Statement) (ind : Option Nat) (own w : List Nat) : Prop :=
  LogicSource.parse (a.proof.statement a.premises) (a.proof.script a.premises) =
    some (goal,ind,a.triples own) ∧ Framed w (a.triples own)

instance (a s i t w) : Decidable (Aligned a s i t w) := by unfold Aligned; infer_instance

def goalOf (goal : Statement) : Option Nat → Formula
  | none => translate .original goal
  | some x => obligations x goal

def elaborate (earlier : Earlier) (a : Input) (w : Frame) : Option Job := do
  let (s,ind,own) ← LogicSource.parse a.proof.goal a.proof.tactics
  let goal ← addUses earlier s a.ids
  if Aligned a goal ind own w then
    some ⟨a.id,s,w,witness w (some (goalOf goal ind)),a.ids,ind⟩
  else none

/-- Unexpanded bytes, expanded bytes, raw frame, and the semantic job
are linked by a single choice of AST, uses and proof steps. -/
structure Linked (earlier : Earlier) (a : Input) (w : Frame) (j : Job) : Prop where
  name : j.name = a.id
  uses : j.uses = a.ids
  frame : j.frame = w
  statement : ∃ own goal,
    LogicSource.parse a.proof.goal a.proof.tactics = some (j.claim,j.inductOn,own) ∧
    addUses earlier j.claim j.uses = some goal ∧ Aligned a goal j.inductOn own w

variable {prev : Earlier} {a : Input} {w : Frame} {j : Job}

theorem elaborate_sound (ok : elaborate prev a w = some j) : Linked prev a w j := by
  unfold elaborate at ok
  obtain ⟨⟨claim,ind,own⟩,source,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨goal,added,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl,own,goal,source,added,by assumption⟩

def read (prev : Earlier) : List Input → List Frame → Option (List Job)
  | [], [] => some []
  | a :: as, w :: ws => do
    let j ← elaborate prev a w
    let js ← read ((j.name,j.claim) :: prev) as ws
    some (j :: js)
  | _, _ => none

inductive BoundList : Earlier → List Input → List Frame → List Job → Prop where
  | nil (prev : Earlier) : BoundList prev [] [] []
  | cons {prev : Earlier} {a : Input} {w : Frame} {j : Job} {as ws js} :
      Linked prev a w j → BoundList ((j.name,j.claim) :: prev) as ws js →
      BoundList prev (a :: as) (w :: ws) (j :: js)

variable {as : List Input} {ws : List Frame} {js : List Job}

theorem read_sound (ok : read prev as ws = some js) : BoundList prev as ws js := by
  induction as generalizing prev ws js with
  | nil => cases ws <;> cases ok; exact .nil _
  | cons a as ih =>
    cases ws <;> rw [read] at ok <;> try contradiction
    obtain ⟨j,hd,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,tl,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact .cons (elaborate_sound hd) (ih tl)

theorem BoundList.exact (h : BoundList prev as ws js) :
    js.map Job.name = as.map Input.id ∧ js.map Job.frame = ws := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons hd _ ih => simp [hd.name,hd.frame,ih]

theorem BoundList.each (h : BoundList prev as ws js) (hit : a ∈ as) :
    ∃ j ∈ js, ∃ w ∈ ws, ∃ prior, Linked prior a w j := by
  induction h with
  | nil => contradiction
  | @cons prev x w j xs ws js hd _ ih =>
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨j,.head _,w,.head _,prev,hd⟩
    obtain ⟨j',hj,w',hw,p,r⟩ := ih hit
    exact ⟨j',.tail _ hj,w',.tail _ hw,p,r⟩

def check (xs : List Bound) (frames : List Frame) : Bool :=
  (read [] (xs.filterMap project) frames).any checkModule

universe u
variable {ι : Type u} {xs : List Bound}

theorem check_sound (pass : check xs ws = true) :
    ∃ js, BoundList [] (xs.filterMap project) ws js ∧ checkModule js = true ∧
      ∀ (M : Interpretation ι) (d : Assignment), ∀ j ∈ js, denotes M d j.claim := by
  unfold check at pass
  cases ok : read [] (xs.filterMap project) ws with
  | none => rw [ok] at pass; contradiction
  | some jobs =>
    rw [ok] at pass
    exact ⟨jobs,read_sound ok,pass,module_sound pass⟩

/-- A semantic theorem about the original statement. Even a completely
untrusted RV64 parser cannot use an unrelated valid stack run instead. -/
theorem source_sound {x : Bound} {p : Logic} (ok : check xs ws = true)
    (mem : x ∈ xs) (logic : x.decl.rule = .logic p) :
    ∃ j, ∃ w ∈ ws, ∃ prior, Linked prior ⟨x.decl.name,p,x.premises⟩ w j ∧
      ∀ (M : Interpretation ι) (d : Assignment), denotes M d j.claim := by
  obtain ⟨js,linked,_,valid⟩ := check_sound (ι := ι) ok
  have hit : Input.mk x.decl.name p x.premises ∈ xs.filterMap project :=
    List.mem_filterMap.mpr ⟨_,mem,by simp [project,logic]⟩
  obtain ⟨j,hj,w,hw,prior,bound⟩ := linked.each hit
  exact ⟨j,w,hw,prior,bound,fun M d => valid M d j hj⟩

end FormLang.Stage2.ProofLogic
