import FormLang.Stage2.ProofLogicGuestSound

/-! Source-level controls. Only small source plans, guards and packed
checks are evaluated. Machine executions and the absence of alternative
accepting exits are applications of the general proofs. -/
namespace FormLang.Stage2.ProofLogic.Tests
open ProofSource LogicCheck Backend.Rv64 NativeBootstrap

private def fact : Logic := ⟨ascii "A -> A",[],ascii "intro; exact 1"⟩
private def again : Logic := ⟨fact.goal,[ascii "id"],ascii "exact 1"⟩
private def first : Decl :=
  ⟨ascii "id",ascii "theorem id : A -> A by logic intro; exact 1",.logic fact⟩
private def second : Decl :=
  ⟨ascii "again",ascii "theorem again : A -> A by logic use id; exact 1",.logic again⟩
private def files : ProofGate.Files :=
  [(ascii "Demo",ascii "F\n" ++ first.line ++ 10 :: second.line)]
private def demo : Plan :=
  ⟨⟨[ascii "F"],[],[first,second]⟩,[⟨first,[]⟩,⟨second,[fact.goal]⟩]⟩

private def identity : Frame :=
  [2,524299, 0,0,0, 2,1,0, 0,0,0, 1,524296,524296]
private def imported : Frame :=
  [2,524302, 0,0,0, 2,1,0, 0,0,0, 1,524296,524296, 1,524299,524299]

private theorem planned : ProofGate.From true files demo := by
  apply ProofGate.plan_iff.mp
  unfold files demo first second again fact ascii
  repeat rw [String.toList_ofList]
  decide +kernel

private theorem prepared : preflight demo.assigned [identity,imported] = true := by decide +kernel

private def Returns (w : Frame) (v : Nat) :=
  Execution w (initialForm w) GP_VA (initialTarget w) v

private theorem returns {xs ws w v} (ok : preflight xs ws = true) (hit : w ∈ ws)
    (bit : (LogicCheck.check w).toNat = v) : Returns w v := by
  have frame := preflight_frame ok hit
  rw [← bit]
  exact execute frame (staged w) (related frame)

private theorem both : Returns identity 1 ∧ Returns imported 1 :=
  ⟨returns prepared (.head _) (by decide +kernel),
   returns prepared (.tail _ (.head _)) (by decide +kernel)⟩

private theorem observed : ∀ w ∈ [identity,imported], DecodedObserved w 1 := by
  intro w hit
  have run : Execution w (initialForm w) GP_VA (initialTarget w) 1 := by
    rcases List.mem_cons.mp hit with rfl | h
    · exact both.1
    · cases List.mem_singleton.mp h; exact both.2
  exact ⟨_,_,_,staged w,related (preflight_frame prepared hit),run.decoded⟩

-- The second proof has no `intro` in its own script. It must use the
-- expansion from the first declaration. Observe only the decoded ECALLs.
private theorem use_sound {ι : Type} :
    ∃ w prior j own, ProofGate.LogicPosition demo [identity,imported] second again w prior j ∧
      LogicSource.parse again.goal again.tactics = some (j.claim,j.inductOn,own) ∧ Returns w 1 ∧
      ∀ (M : Interpretation ι) (a : LogicLedger.Assignment), LogicLedger.denotes M a j.claim :=
  planned.logic_sound prepared (fun w hit => .inr (observed w hit)) (.tail _ (.head _)) rfl

-- No term or affine job reads this snapshot's payload or image. Recover
-- replay from the executed jobs, the exact wire and the snapshot guards.
private theorem replayed {s : TermQuote.Snapshot} (program : s.source = demo.source.program)
    (spans : s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664) :
    ProofGate.replay true files s ⟨demo.emit.bytes,2,[identity,imported],[],none⟩ = true := by
  have pass := check_of_runs prepared (fun w hit => .inr (observed w hit))
  obtain ⟨_,plan⟩ := planned
  exact ProofGate.replay_execution_iff.mpr ⟨demo,planned,rfl,plan.wire.mpr rfl,program,spans,
    rfl,prepared,(check_execution_iff.mp pass).2,rfl⟩

private def direct (line : List Nat) : List Bound :=
  (ProofSource.read line).toList.map (fun d => ⟨d,[]⟩)

private def wrong := direct (ascii "theorem no : A -> B by logic intro; exact 1")
private def distinct : Frame :=
  [2,524302, 0,0,0, 2,1,0, 0,0,0, 0,0,0, 1,524296,524299]

-- Complete parse and correct graph for A -> B. It is the *checker*
-- that rejects, not the correspondence or spelling guards.
private theorem wrong_proof : preflight wrong [distinct] = true ∧ Returns distinct 0 ∧
    ¬FormObserved distinct 1 ∧ ¬DecodedObserved distinct 1 := by
  have ok : preflight wrong [distinct] = true := by decide +kernel
  have bad : check wrong [distinct] = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    have accepted := (check_split.mp pass).2 distinct (.head _)
    exact (by decide +kernel : LogicCheck.check distinct ≠ true) accepted
  obtain ⟨w,hit,run,no⟩ := ((check_false_iff.mp bad).resolve_left (by rw [ok]; decide)).2
  cases List.mem_singleton.mp hit
  exact ⟨ok,run,no⟩

-- The same tactic words on A -> A really do execute successfully. They
-- cannot prove A -> B by pointing both children at a single atom.
private theorem forged : Returns identity 1 ∧ preflight wrong [identity] = false ∧
    check wrong [identity] = false := by
  have bad : preflight wrong [identity] = false := by decide +kernel
  exact ⟨both.1,bad,check_false_iff.mpr (.inl bad)⟩

private theorem boundaries :
    preflight demo.assigned [imported,identity] = false ∧
    preflight demo.assigned [identity] = false ∧
    preflight demo.assigned [identity,imported,imported] = false := by decide +kernel

-- All eight opcodes, including both uses of the inherited fresh index.
private theorem quantified : Returns Regression.indexedFrame 1 := by
  let xs := direct (ascii "theorem indexed : (forall i. P[i] & (P[i] -> Q[i])) -> " ++
    ascii "forall j. Q[j] & Q[j] by logic intro; generalize x; split; at 1 x; cases 2; " ++
    ascii "mp 4 3; exact 5; at 1 x; cases 2; apply 4; exact 3")
  have ok : preflight xs [Regression.indexedFrame] = true := by
    unfold xs ascii
    repeat rw [String.toList_ofList]
    decide +kernel
  exact returns ok (.head _) (by decide +kernel)

-- The ledger directive contributes no opcode. The root instead expands
-- to the nil and cons obligations from the real Ledger.form declaration.
private theorem induction_job : Returns LogicLedger.Regression.decompose.frame 1 := by
  let xs := direct (ascii "theorem decompose : Holds[X,Y] -> Holds[X] & Holds[Y] by logic " ++
    ascii "induction X; split; intro; split; intro; exact 2; exact 1; intro; intro; " ++
    ascii "cases 2; mp 1 4; cases 5; split; split; exact 3; exact 6; exact 7")
  have ok : preflight xs [LogicLedger.Regression.decompose.frame] = true := by
    unfold xs ascii
    repeat rw [String.toList_ofList]
    decide +kernel
  exact returns ok (.head _) (by decide +kernel)

end FormLang.Stage2.ProofLogic.Tests
