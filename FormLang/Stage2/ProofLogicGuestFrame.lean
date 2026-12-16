import FormLang.Stage2.ProofLogic
import FormLang.Stage2.LogicGuestFrame

/-! Packed logic admission supplies the guest's entire readable arena. Use
only labeled addresses, not all words after the script. Neither padding nor
unused binder templates have to be readable nodes. -/
namespace FormLang.Stage2.ProofLogic
open ProofSource LogicCheck LogicLedger

variable {w : Frame} {t : List Nat} {L : Labels} {f : Formula} {c : Certificate}

/-- Every edge traversed by the guest remains inside the domain of the
checked labels. The specialization check includes all published rows. -/
theorem Framed.arena (fr : Framed w t) (rep : Represents w L) :
    LogicGuest.Arena w (fun p => ∃ f, L p = some f) := by
  refine ⟨Nat.le_trans (Nat.add_le_add_left fr.2.2.1 base) (by decide), fr.1, ?_, ?_, ?_⟩
  · rintro p ⟨f, lab⟩
    cases read : triple w p with
    | none =>
      have ok := rep lab
      unfold nodeOK at ok
      rw [read] at ok
      contradiction
    | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
  · rintro p tag a b ⟨f, lab⟩ read kind
    have ok := rep lab
    unfold nodeOK at ok
    rw [read] at ok
    rcases kind with rfl | rfl <;> cases f <;> try contradiction
    all_goals
      obtain ⟨left, right⟩ := of_decide_eq_true ok
      exact ⟨⟨_, left⟩, ⟨_, right⟩⟩
  · rintro p table n i ⟨f, lab⟩ read lo hi
    have ok := rep lab
    unfold nodeOK at ok
    rw [read] at ok
    cases f <;> try contradiction
    have rows := (Bool.and_eq_true_iff.mp ok).2
    have hit := List.all_eq_true.mp rows (i-1) (List.mem_range.mpr (by omega))
    obtain ⟨q, addr, labeled⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true hit)
    exact ⟨q, addr, _, labeled⟩

theorem Framed.guest (fr : Framed w t) (rep : Represents w L)
    (root : w[1]?.bind L = some f) (steps : ∃ ts, script w = some ts) :
    LogicGuest.Framed w := by
  obtain ⟨p, addr, lab⟩ := Option.bind_eq_some_iff.mp root
  exact ⟨⟨_, p, fr.arena rep, addr, f, lab⟩, steps⟩

/-- No separate staging, decoding or arena test at the admission gate. -/
theorem Framed.verified (fr : Framed w t) (ok : verify w c f = true) :
    LogicGuest.Framed w ∧ LogicCheck.check w = true := by
  obtain ⟨rep, root, _, pass⟩ := verify_spec ok
  refine ⟨fr.guest rep root ?_, pass⟩
  cases h : script w with
  | none => simp [LogicCheck.check, h] at pass
  | some ts => exact ⟨ts, rfl⟩

universe u
variable {ι : Type u} {prev : Earlier} {a : Input} {j : Job}

/-- One position of a successful module check. The ledger environment is
exactly the one used to align the two source parses, not a free import list. -/
structure Checked (ι : Type u) (prev : Earlier) (a : Input) (w : Frame) (j : Job) : Prop
    extends Linked prev a w j where
  ledger : j.check prev = true
  valid : ∀ (M : Interpretation ι) (d : Assignment), denotes M d j.claim

/-- Recover the verified formula for these very source bytes. An induction
job has no uses, so its expanded goal is the original claim. -/
theorem Checked.expanded (ok : Checked ι prev a w j) :
    ∃ own goal,
      LogicSource.parse a.proof.goal a.proof.tactics = some (j.claim,j.inductOn,own) ∧
      addUses prev j.claim j.uses = some goal ∧ Aligned a goal j.inductOn own w ∧
      verify w j.certificate (goalOf goal j.inductOn) = true := by
  obtain ⟨own, goal, source, added, align⟩ := ok.statement
  refine ⟨own, goal, source, added, align, ?_⟩
  rw [← ok.frame]
  have pass := (Bool.and_eq_true_iff.mp ok.ledger).2
  cases ind : j.inductOn with
  | none =>
    simp only [ind, added] at pass
    exact (Bool.and_eq_true_iff.mp pass).2
  | some x =>
    simp only [ind] at pass
    obtain ⟨guarded, proof⟩ := Bool.and_eq_true_iff.mp pass
    have empty := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp guarded).1
    rw [empty, addUses] at added
    cases added
    exact proof

theorem Checked.guest (ok : Checked ι prev a w j) :
    LogicGuest.Framed w ∧ LogicCheck.check w = true := by
  obtain ⟨_, _, _, _, align, verified⟩ := ok.expanded
  exact align.2.verified verified

variable {xs : List Bound} {ws : List Frame}

/-- Position-by-position coverage, even if multiple jobs submit identical
word lists. Unfold the module fold once, then induct over the linked jobs
and ledger checks together, keeping the exact preceding environment. -/
theorem check_frames (pass : check xs ws = true) :
    (xs.filterMap project).length = ws.length ∧
    ∀ {i : Nat} {a w}, (xs.filterMap project)[i]? = some a → ws[i]? = some w →
      ∃ prev j, Checked ι prev a w j := by
  obtain ⟨js, bound, accepted, valid⟩ := check_sound (ι := ι) pass
  clear pass
  generalize xs.filterMap project = inputs at bound ⊢
  unfold checkModule at accepted
  generalize ([] : Earlier) = prior at bound accepted
  induction bound with
  | nil => simp
  | @cons prev a w j as ws js link _ ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨len, more⟩ := ih (fun M d k hk => valid M d k (.tail _ hk)) tail
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro i b v src frame
    cases i with
    | zero =>
      cases src
      cases frame
      exact ⟨prev, j, link, head, fun M d => valid M d j (.head _)⟩
    | succ i => exact more src frame

/-- No submitted frame can be skipped or attached to a non-logic job. -/
theorem checked_frame (pass : check xs ws = true) (hit : w ∈ ws) :
    ∃ x ∈ xs, ∃ p prev j, x.decl.rule = .logic p ∧
      Checked ι prev ⟨x.decl.name,p,x.premises⟩ w j := by
  obtain ⟨len, atPos⟩ := check_frames (ι := ι) pass
  obtain ⟨i, addr⟩ := List.getElem?_of_mem hit
  have inside : i < (xs.filterMap project).length := by
    rw [len]; exact (List.getElem?_eq_some_iff.mp addr).choose
  have src := List.getElem?_eq_getElem inside
  obtain ⟨prev, j, ok⟩ := atPos src addr
  obtain ⟨x, mem, found⟩ := List.mem_filterMap.mp (List.mem_of_getElem? src)
  rw [project] at found
  split at found <;> try contradiction
  rename_i p rule
  rw [← Option.some.inj found] at ok
  exact ⟨x, mem, p, prev, j, rule, ok⟩

theorem guest_frame (pass : check xs ws = true) (hit : w ∈ ws) :
    LogicGuest.Framed w ∧ LogicCheck.check w = true := by
  obtain ⟨_, _, _, _, _, _, ok⟩ := checked_frame (ι := Empty) pass hit
  exact ok.guest

end FormLang.Stage2.ProofLogic
