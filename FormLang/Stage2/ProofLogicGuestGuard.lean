import FormLang.Stage2.ProofLogicGuestFrame

/-! Factor the existing module verifier at the call to the packed logic
checker. `preflight` checks source and frame correspondence, *not* tactic
success. Even on a failed deduction it gives the guest a closed, readable
arena and the exact expanded command stream. -/
namespace FormLang.Stage2.ProofLogic
open ProofSource LogicCheck LogicLedger

variable {w : Frame} {raw : List Nat} {a : Input} {goal : Statement}
  {ind : Option Nat} {prev : Earlier} {j : Job}

/-- Recover the actual staged header and payload, leaving all graph and
instance words unconstrained. -/
theorem Framed.payload (fr : Framed w raw) :
    ∃ root rest, w = raw.length / 3 :: root :: (raw ++ rest) := by
  obtain ⟨_,size,_,_,_,_,_,count,bytes⟩ := fr
  match w with
  | [] | [_] => simp at size
  | n :: root :: data =>
    change raw.length = 3 * n at count
    change data.take raw.length = raw at bytes
    have join := List.take_append_drop raw.length data
    rw [bytes] at join
    exact ⟨root, data.drop raw.length, by rw [join, show raw.length / 3 = n by omega]⟩

/-- In particular, the induction case needs no script-decoding premise.
It is not covered by the direct case's `introPrefix` check. -/
theorem Aligned.decoded (align : Aligned a goal ind raw w) :
    ∃ steps, LogicSource.Parsed (a.proof.statement a.premises) (a.proof.script a.premises)
      goal ind steps ∧ LogicSource.Numbered 0 steps ∧ script w = some steps := by
  obtain ⟨steps,parsed,numbered,_,decode⟩ := LogicSource.parse_script align.1
  obtain ⟨root,rest,eq⟩ := align.2.payload
  exact ⟨steps,parsed,numbered,by rw [eq]; exact decode root rest⟩

/-- The syntactic part of `LogicCheck.verify`, including *all* published
specializations. There is no call to `LogicCheck.check` or `run` here. -/
def correspondence (w : Frame) (c : Certificate) (f : Formula) : Bool :=
  decide (f.level = 0 ∧ w[1]?.bind (labels c) = some f) &&
    c.all (fun (p,x) => nodeOK w (labels c) p x)

theorem correspondence_spec {c f} (ok : correspondence w c f = true) :
    Represents w (labels c) ∧ w[1]?.bind (labels c) = some f ∧ f.level = 0 := by
  obtain ⟨header,nodes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨closed,root⟩ := of_decide_eq_true header
  refine ⟨?_,root,closed⟩
  intro p φ lab
  have mem : (p,φ) ∈ c := by
    obtain ⟨pre,post,rfl,_⟩ := List.lookup_eq_some_iff.mp lab
    simp
  exact List.all_eq_true.mp nodes _ mem

/-- The remaining guards in `LogicLedger.Job.check`. Name freshness, use
resolution, intro prefix, induction eligibility and the witness are checked
independently of the checker bit. -/
def guards (prev : Earlier) (j : Job) : Bool :=
  (prev.lookup j.name).isNone &&
  match j.inductOn with
  | some x => j.uses.isEmpty && admissible x j.claim &&
    correspondence j.frame j.certificate (obligations x j.claim)
  | none =>
    match addUses prev j.claim j.uses with
    | none => false
    | some expanded => (script j.frame).any (introPrefix j.uses.length) &&
      correspondence j.frame j.certificate (translate .original expanded)

theorem job_split (prev : Earlier) (j : Job) :
    j.check prev = (guards prev j && LogicCheck.check j.frame) := by
  cases i : j.inductOn <;> cases u : addUses prev j.claim j.uses <;>
    simp only [Job.check, guards, i, u, verify, correspondence, Bool.and_assoc,
      Bool.and_false, Bool.false_and]

/-- One source position, before executing any tactic. -/
structure Ready (prev : Earlier) (a : Input) (w : Frame) (j : Job) : Prop
    extends Linked prev a w j where
  guarded : guards prev j = true

theorem Checked.ready {ι} (ok : Checked ι prev a w j) : Ready prev a w j :=
  ⟨ok.toLinked, (Bool.and_eq_true_iff.mp ((job_split prev j).symm.trans ok.ledger)).1⟩

theorem Ready.bit (ok : Ready prev a w j) : j.check prev = LogicCheck.check w := by
  rw [job_split,ok.guarded,Bool.true_and,ok.frame]

/-- The formula checked against the labels is the source goal, after use
expansion or induction. The source parse and all three passes belong to
this same job, even if the last tactic is going to fail. -/
theorem Ready.expanded (ok : Ready prev a w j) :
    ∃ own goal,
      LogicSource.parse a.proof.goal a.proof.tactics = some (j.claim,j.inductOn,own) ∧
      addUses prev j.claim j.uses = some goal ∧ Aligned a goal j.inductOn own w ∧
      correspondence w j.certificate (goalOf goal j.inductOn) = true := by
  obtain ⟨own,expanded,source,added,align⟩ := ok.statement
  refine ⟨own,expanded,source,added,align,?_⟩
  rw [← ok.frame]
  have pass := (Bool.and_eq_true_iff.mp ok.guarded).2
  cases i : j.inductOn with
  | none =>
    simp only [i,added] at pass
    exact (Bool.and_eq_true_iff.mp pass).2
  | some x =>
    simp only [i] at pass
    obtain ⟨guarded,nodes⟩ := Bool.and_eq_true_iff.mp pass
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp guarded).1
    rw [empty,addUses] at added
    cases added
    exact nodes

theorem Ready.guest (ok : Ready prev a w j) : LogicGuest.Framed w := by
  obtain ⟨_,_,_,_,align,nodes⟩ := ok.expanded
  obtain ⟨rep,root,_⟩ := correspondence_spec nodes
  obtain ⟨steps,_,_,read⟩ := align.decoded
  exact align.2.guest rep root ⟨steps,read⟩

private def prepareFrom (prev : Earlier) : List Job → Bool
  | [] => true
  | j :: js => guards prev j && prepareFrom ((j.name,j.claim) :: prev) js

/-- Reuse the real source elaborator, including its witness construction.
No graph, label, expansion, import or parser-success premise is needed. -/
def preflight (xs : List Bound) (ws : List Frame) : Bool :=
  (read [] (xs.filterMap project) ws).any (prepareFrom [])

variable {xs : List Bound} {ws : List Frame}

/-- Exact factorization for *all* data, including failures before the
checker call, missing and extra frames, and invalid scripts. -/
theorem check_split : check xs ws = true ↔ preflight xs ws = true ∧
    ∀ w ∈ ws, LogicCheck.check w = true := by
  unfold check preflight
  cases h : read [] (xs.filterMap project) ws with
  | none => simp
  | some js =>
    have bound := read_sound h
    clear h
    simp only [Option.any_some,checkModule]
    generalize xs.filterMap project = inputs at bound
    generalize ([] : Earlier) = prior at bound ⊢
    induction bound with
    | nil => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => rfl⟩
    | @cons prev a w j as ws js link _ ih =>
      rw [prepareFrom,Bool.and_eq_true,List.forall_mem_cons]
      constructor
      · intro all
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
        rw [job_split,link.frame,Bool.and_eq_true] at head
        obtain ⟨ready,rest⟩ := ih.mp tail
        exact ⟨⟨head.1,ready⟩,head.2,rest⟩
      · rintro ⟨⟨head,ready⟩,first,rest⟩
        have pass : j.check prev = true := by rw [job_split,link.frame,head,first]; rfl
        exact Bool.and_eq_true_iff.mpr ⟨pass,ih.mpr ⟨ready,rest⟩⟩

/-- Match positions, not just equal word lists. Recover the exact result
of `elaborate` from the ordered prefix used by the module reader. -/
theorem preflight_at (ok : preflight xs ws = true) :
    (xs.filterMap project).length = ws.length ∧
    ∀ {i : Nat} {a w}, (xs.filterMap project)[i]? = some a → ws[i]? = some w →
      ∃ prev j, elaborate prev a w = some j ∧ Ready prev a w j := by
  obtain ⟨js,parsed,ready⟩ := (Option.any_eq_true _ _).mp ok
  clear ok
  generalize xs.filterMap project = inputs at parsed ⊢
  generalize ([] : Earlier) = prior at parsed ready
  induction inputs generalizing prior ws js with
  | nil => cases ws <;> cases parsed; simp
  | cons a as ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [read] at parsed
      obtain ⟨j,head,parsed⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨rest,tail,parsed⟩ := Option.bind_eq_some_iff.mp parsed
      cases parsed
      obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ready
      obtain ⟨size,more⟩ := ih rest _ tail later
      refine ⟨congrArg Nat.succ size,?_⟩
      intro i a' w' src frame
      cases i with
      | zero =>
        cases src
        cases frame
        exact ⟨prior,j,head,elaborate_sound head,first⟩
      | succ i => exact more src frame

theorem preflight_frame (ok : preflight xs ws = true) (hit : w ∈ ws) : LogicGuest.Framed w := by
  obtain ⟨size,each⟩ := preflight_at ok
  obtain ⟨i,addr⟩ := List.getElem?_of_mem hit
  have inside : i < (xs.filterMap project).length := by
    rw [size]; exact (List.getElem?_eq_some_iff.mp addr).choose
  obtain ⟨_,_,_,ready⟩ := each (List.getElem?_eq_getElem inside) addr
  exact ready.guest

end FormLang.Stage2.ProofLogic
