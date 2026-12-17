import FormLang.Stage2.LogicPreflightSource
import FormLang.Stage2.LogicParserGuestChecker
import FormLang.Stage2.ProofLogicWitness

/-!
# Slot 12 publications to source preflight

Read the module in source order, maintaining the correspondence of the
source lookup and the ledger lookup at the current position. Each published
frame represents the expanded goal. Its footprint pays for reconstructing
the certificate used by the real elaborator, without a slot 13 verdict.
-/
namespace FormLang.Stage2

namespace ProofLogic
open LogicCheck LogicLedger

private theorem base_level (ks path) : (formulaOps.base ks path).level = 0 := by
  cases path <;> rfl

private theorem expand_level (ks m path) : (formulaOps.expand ks m path).level = 0 := by
  cases m <;> cases path <;> try rfl
  · rw [Ops.expand]; split <;> exact base_level _ _
  · rw [Ops.expand]; split <;> rfl

private theorem translate_level (m s) : (translate m s).level = 0 := by
  unfold translate
  generalize keys s = ks
  induction s with
  | name | extra => rfl
  | ledger => exact expand_level _ _ _
  | imp _ _ left right | conj _ _ left right =>
    rw [Expr.lower]
    exact congr (congrArg Nat.max left) right

theorem goalOf_level (s ind) : (goalOf s ind).level = 0 := by
  cases ind with
  | none => exact translate_level _ _
  | some => simp only [goalOf,obligations,Formula.level,translate_level,Nat.max_self]

end ProofLogic

/-- All required label lookups and the node checks of the *reconstructed*
certificate, not just the original existential labelling, succeed. -/
theorem LogicParserGuest.Published.correspondence {w goal ind steps}
    (pub : LogicParserGuest.Published w goal ind steps) :
    ProofLogic.correspondence w (ProofLogic.witness w (some (ProofLogic.goalOf goal ind)))
      (ProofLogic.goalOf goal ind) = true := by
  obtain ⟨_,_,_,_,rep,root,fp⟩ := pub.2
  obtain ⟨_,found,nodes⟩ := ProofLogic.witness_complete rep root fp
  simp only [ProofLogic.correspondence,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨ProofLogic.goalOf_level _ _,found⟩,fun ⟨_,_⟩ hit => nodes _ hit⟩

namespace ProofLogic
open ProofSource (Decl Bound Dependencies Scoped)
open LogicCheck (Frame)
open LogicLedger
open LogicSource (ident pack)
open LogicParserGuest (Published)

private def code (d : Decl) := ident d.name

/-- The mapping only includes earlier *logic* declarations and retains
their original claims. No proof checks on the earlier jobs are needed. -/
private structure History (prior : List Decl) (prev : Earlier) : Prop where
  miss : ∀ n ∉ prior.map code, prev.lookup n = none
  hit : ∀ {name g}, ProofSource.Earlier prior name g →
    ∃ s, prev.lookup (ident name) = some s ∧ LogicSource.Claim g s

variable {prior : List Decl} {prev : Earlier} {a : Input} {w : Frame} {j : Job}

private theorem History.empty : History [] [] := by
  refine ⟨fun _ _ => rfl,?_⟩
  rintro _ _ ⟨_,_,h,_⟩; contradiction

private theorem History.skip {d : Decl} (hist : History prior prev)
    (other : ∀ p, d.rule ≠ .logic p) : History (d :: prior) prev := by
  refine ⟨fun n fresh => hist.miss n (fun hit => fresh (.tail _ hit)),?_⟩
  rintro name g ⟨line,p,mem,rfl⟩
  rcases List.mem_cons.mp mem with rfl | old
  · exact absurd rfl (other p)
  · exact hist.hit ⟨line,p,old,rfl⟩

private theorem History.push {line} (hist : History prior prev) (fresh : a.id ∉ prior.map code)
    (ready : Ready prev a w j) :
    History (⟨a.name,line,.logic a.proof⟩ :: prior) ((j.name,j.claim) :: prev) := by
  rw [ready.name]
  constructor
  · intro n hn
    have ne : n ≠ a.id := fun eq => hn (eq.symm ▸ List.Mem.head _)
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact hist.miss n (fun hit => hn (.tail _ hit))
  · rintro name g ⟨line',p,mem,rfl⟩
    rcases List.mem_cons.mp mem with here | old
    · cases here
      obtain ⟨_,_,src,_⟩ := ready.statement
      obtain ⟨_,grammar,_⟩ := LogicSource.parse_iff.mp src
      exact ⟨_,List.lookup_cons_self,grammar.claim⟩
    · have ne : ident name ≠ a.id := fun eq => fresh (List.mem_map.mpr ⟨_,old,eq⟩)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      exact hist.hit ⟨_,_,old,rfl⟩

private theorem History.ready {goal ind steps} (hist : History prior prev)
    (fresh : a.id ∉ prior.map code) (deps : Dependencies prior a.proof.uses a.premises)
    (parsed : LogicSource.parse (a.proof.statement a.premises) (a.proof.script a.premises) =
      some (goal,ind,pack steps)) (pub : Published w goal ind steps) :
    ∃ j, elaborate prev a w = some j ∧ Ready prev a w j := by
  obtain ⟨claim,own,src,added,packed,intros,direct⟩ := deps.unexpand hist.hit (pub.decoded parsed).1
  change addUses prev claim a.ids = some goal at added
  change pack steps = a.triples own at packed
  have aligned : Aligned a goal ind own w := by rw [Aligned,← packed]; exact ⟨parsed,pub.1⟩
  let j : Job := ⟨a.id,claim,w,witness w (some (goalOf goal ind)),a.ids,ind⟩
  have made : elaborate prev a w = some j := by
    simp only [elaborate,src,Bind.bind,Option.bind,added,ite_eq_left aligned]; rfl
  refine ⟨j,made,elaborate_sound made,?_⟩
  have nodes := pub.correspondence
  simp only [guards,j,hist.miss _ fresh,Option.isNone_none,Bool.true_and]
  cases ind with
  | none =>
    simp only [added,pub.script,Option.any_some]
    exact Bool.and_eq_true_iff.mpr ⟨intros,nodes⟩
  | some x =>
    have empty : a.ids = [] := direct.resolve_left (by simp)
    rw [empty,addUses] at added
    cases added
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.isEmpty_iff.mpr empty,LogicSource.parse_induction src⟩,nodes⟩

/-- One publication for each *expanded* input suffices. The ledger and the
unexpanded parses are recovered here, not requested from the publisher.
Nonlogical declarations advance the scope but consume no frames. -/
theorem preflight_of_publications {ds : List Decl} {xs : List Bound} {publish : Input → Frame}
    (scope : Scoped [] ds xs) (distinct : ((ds.map Decl.name).map ident).Nodup)
    (observed : ∀ a ∈ xs.filterMap project, ∃ goal ind steps,
      LogicSource.parse (a.proof.statement a.premises) (a.proof.script a.premises) =
        some (goal,ind,pack steps) ∧ Published (publish a) goal ind steps) :
    preflight xs ((xs.filterMap project).map publish) = true := by
  have hist := History.empty
  have names : ((([] : List Decl).reverse ++ ds).map code).Nodup := by
    rw [List.map_map] at distinct
    exact distinct
  clear distinct
  unfold preflight
  apply (Option.any_eq_true _ _).mpr
  generalize ([] : List Decl) = prior at scope hist names
  generalize ([] : Earlier) = prev at hist ⊢
  induction scope generalizing prev with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons prior d ds gs rest hd _ ih =>
    have next : (((d :: prior).reverse ++ ds).map code).Nodup := by simpa using names
    have fresh : code d ∉ prior.map code := by
      rw [List.map_append,List.map_reverse,List.map_cons,List.nodup_append] at names
      intro mem
      exact names.2.2 _ (List.mem_reverse.mpr mem) _ (.head _) rfl
    obtain ⟨name,line,r⟩ := d
    cases r with
    | term | affine =>
      exact ih observed next prev (hist.skip (by intro p eq; cases eq))
    | logic p =>
      let a : Input := ⟨name,p,gs⟩
      obtain ⟨_,_,_,parsed,pub⟩ := observed a (.head _)
      have deps : Dependencies prior p.uses gs := hd.1
      obtain ⟨j,made,ready⟩ := hist.ready (a := a) fresh deps parsed pub
      obtain ⟨js,readTail,pass⟩ := ih (fun b h => observed b (.tail _ h)) next _
        (hist.push (a := a) fresh ready)
      refine ⟨j :: js,?_,Bool.and_eq_true_iff.mpr ⟨ready.guarded,pass⟩⟩
      change read prev (a :: rest.filterMap project)
        (publish a :: (rest.filterMap project).map publish) = _
      rw [read,made]
      simp only [Bind.bind,Option.bind,readTail]

end ProofLogic
end FormLang.Stage2
