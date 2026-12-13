import FormLang.Backend.X64Tso

/-! Automatic store/load repair for the straight-line Sys fragment. -/
namespace FormLang.Sys.Tso.SC.Repair
open Isa Backend.X64

/-- The flag requests a basic fence immediately before this instruction. -/
def advance (d : Mark) : Basic → Option (Mark × Bool)
  | .ldw .. | .stw .. => none
  | .st x _ => some (.known x, false)
  | .fence => some (.clean, false)
  | .ld rd ra => if d.permits ra then some (d.clobber rd, false) else some (.clean, true)
  | .li rd _ | .add rd .. | .sub rd .. => some (d.clobber rd, false)

def insert (d : Mark) : List TOp → Option (List Basic)
  | [] => some []
  | .basic b :: p => do
    let (next, need) ← advance d b
    let rest ← insert next p
    return if need then .fence :: b :: rest else b :: rest
  | _ => none

def supported : TOp → Bool
  | .basic (.ldw ..) | .basic (.stw ..) => false
  | .basic _ => true
  | _ => false

theorem insert_domain (p : List TOp) (d : Mark) : (insert d p).isSome = p.all supported := by
  induction p generalizing d with
  | nil => rfl
  | cons op p ih =>
    cases op with
    | basic b =>
      cases b <;> simp [insert,advance,supported]
      all_goals try split
      all_goals try simp
      all_goals
        generalize e : insert _ p = r
        have ok := (congrArg Option.isSome e).symm.trans (ih _)
        rw [← ok]
        cases r <;> rfl
    | _ => rfl

/-- Keep every operation, including existing fences, in order. -/
inductive Inserts : List TOp → List Basic → Prop where
  | nil : Inserts [] []
  | keep {p q b} : Inserts p q → Inserts (.basic b :: p) (b :: q)
  | guardLoad {p q rd ra} : Inserts p q →
      Inserts (.basic (.ld rd ra) :: p) (.fence :: .ld rd ra :: q)

theorem insert_spec {p q d} (h : insert d p = some q) :
    Inserts p q ∧ scan d (q.map TOp.basic) := by
  induction p generalizing d q with
  | nil => simp [insert] at h; subst q; exact ⟨.nil,rfl⟩
  | cons op p ih =>
    cases op with
    | basic b =>
      obtain ⟨⟨next,need⟩,ha⟩ : ∃ a, advance d b = some a := by
        cases e : advance d b <;> simp [insert,e] at h ⊢
      obtain ⟨tail,ht⟩ : ∃ t, insert next p = some t := by
        cases e : insert next p <;> simp [insert,ha,e] at h ⊢
      obtain ⟨rel,ok⟩ := ih ht
      simp [insert,ha,ht] at h
      subst q
      cases b <;> simp [advance] at ha
      case ld rd ra =>
        split at ha <;> obtain ⟨rfl,rfl⟩ := Option.some.inj ha |> Prod.mk.inj
        · exact ⟨.keep rel, by simp [scan, *]⟩
        · exact ⟨.guardLoad rel, by simpa [scan,Mark.permits,Mark.clobber] using ok⟩
      all_goals obtain ⟨rfl,rfl⟩ := ha; exact ⟨.keep rel,ok⟩
    | _ => simp [insert] at h

/-- Starting the competitor clean can save at most one fence: after our first
forced fence the marks agree again, unless a store already reset both. -/
private theorem insert_bound {p r d q} (alt : Inserts p r) (h : insert d p = some q) :
    (scan d (r.map TOp.basic) → q.length ≤ r.length) ∧
    (scan .clean (r.map TOp.basic) → q.length ≤ r.length + 1) := by
  induction alt generalizing d q with
  | nil => simp [insert] at h; subst q; simp
  | @keep p r b _ ih =>
    obtain ⟨⟨next,need⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,ht,result⟩ := Option.bind_eq_some_iff.mp h
    specialize ih ht
    cases b <;> simp [advance] at ha
    case ld rd ra =>
      split at ha <;> obtain ⟨rfl,rfl⟩ := Option.some.inj ha |> Prod.mk.inj
      · cases result
        simp [scan, *]
        exact ⟨ih.1,fun _ => ih.2⟩
      · cases result
        simp [scan, *]
        exact fun _ => ih.1
    all_goals
      obtain ⟨rfl,rfl⟩ := ha
      cases result
      simp [scan]
      first | exact ⟨ih.1,ih.2⟩ | exact ⟨ih.1,fun ok => Nat.le_succ_of_le (ih.1 ok)⟩
  | @guardLoad p r rd ra _ ih =>
    rw [insert,advance] at h
    split at h
    all_goals
      obtain ⟨_,eq,h'⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      obtain ⟨tail,ht,result⟩ := Option.bind_eq_some_iff.mp h'
      specialize ih ht
      cases result
      simp [scan,Mark.permits,Mark.clobber]
      first | exact ⟨ih.2,fun ok => Nat.le_succ_of_le (ih.2 ok)⟩
            | exact ⟨ih.1,fun ok => Nat.le_succ_of_le (ih.1 ok)⟩

/-- Minimum number of added fences among scan-passing load guards. Both
outputs retain the same original operations, so length compares fence cost. -/
theorem insert_minimal {p r d q} (h : insert d p = some q) (alt : Inserts p r)
    (ok : scan d (r.map TOp.basic)) : q.length ≤ r.length :=
  (insert_bound alt h).1 ok

def stmt : List Basic → Stmt
  | [] => .asm []
  | b :: bs => .seq (.basic b) (stmt bs)

theorem projection (q : List Basic) : ofStmt (stmt q) = some (q.map TOp.basic) ∧
    compile (stmt q) = q.map Instr.basic := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b q ih => simp [stmt,ofStmt,compile,ih.1,ih.2]

def repair (m : Sys α) := (thread m).bind (insert .clean)

private def runOp (st : MSt) : TOp → MSt
  | .basic b => execB b st
  | _ => st

private theorem ofStmt_run {s p} (h : ofStmt s = some p) (st : MSt) :
    srun s st = p.foldl runOp st := by
  induction s generalizing p st with
  | basic => simp [ofStmt] at h; subst p; rfl
  | seq s t a b =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [srun,a hx,b hy,List.foldl_append]
  | asm code => cases code <;> simp [ofStmt] at h; subst p; rfl
  | _ => simp [ofStmt] at h

theorem repair_run {m : Sys α} {q} (h : repair m = some q) (st : MSt) :
    srun (stmt q) st = srun (gen m) st := by
  obtain ⟨p,hp,hi⟩ := Option.bind_eq_some_iff.mp h
  rw [ofStmt_run hp]
  have rel := (insert_spec hi).1
  clear hi hp h
  induction rel generalizing st with
  | nil => rfl
  | keep _ ih | guardLoad _ ih => exact ih _

theorem checkSys_sc {c d : Cfg}
    (h : ∀ t ∈ c.ths, t.buf = [] ∧ ∃ m : Sys Unit, thread m = some t.prog ∧ checkSys m)
    (fin : Final d) : Reach c d ↔ Runs c d := by
  apply final_iff _ fin
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨empty,m,eq,ok⟩ := h t ht
  simp [checkSys,eq] at ok
  simp [empty,ok]

theorem repair_spec {m : Sys α} {q} (h : repair m = some q) :
    (∃ p, thread m = some p ∧ Inserts p q) ∧ checkSys (Sys.emit (stmt q)) := by
  obtain ⟨p,hp,hi⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rel,ok⟩ := insert_spec hi
  exact ⟨⟨p,hp,rel⟩,(checkSys_iff _).mpr ⟨_,(projection q).1,ok⟩⟩

/-- Use the ordinary Form compiler and encoder, without ABI wrapper or RET. -/
def body (s : Stmt) : Option (List UInt8) := do
  let code ← (lowerA (compile s) []).toOption
  let bytes ← (encodeAll code).toOption
  return bytes.data.toList

private theorem lower_eq (q : List Basic) (C : List Instr) (k : Nat) :
    (lowerFrom C [] k (q.map Instr.basic)).toOption = TsoCheck.lower (q.map TOp.basic) := by
  induction q generalizing k with
  | nil => rfl
  | cons b q ih =>
    specialize ih (k+1)
    cases e : lowerB b <;> cases g : lowerFrom C [] (k+1) (q.map Instr.basic) <;>
      simp [lowerFrom,lowerI,TsoCheck.lower,e,g,← ih,Except.toOption] <;> rfl

theorem body_eq (q : List Basic) : body (stmt q) = TsoCheck.emit (q.map TOp.basic) := by
  unfold body TsoCheck.emit lowerA
  rw [(projection q).2,lower_eq]
  cases TsoCheck.lower (q.map TOp.basic) with
  | none => rfl
  | some code =>
    simp only [pure, bind, Option.bind, encodeAll]
    cases encFrom code 0 code with
    | error => rfl
    | ok bs => exact congrArg some (List.toList_toArray (as := bs))

def build (m : Sys α) : Option (List Basic × List UInt8) := do
  let q ← repair m
  let bytes ← body (stmt q)
  return (q,bytes)

theorem build_spec {m : Sys α} {q bytes} (h : build m = some (q,bytes)) :
    repair m = some q ∧ body (stmt q) = some bytes ∧ TsoCheck.admit (q.map TOp.basic) bytes := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨ha,hb,Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true (by rwa [← body_eq])⟩⟩
  obtain ⟨_,_,hi⟩ := Option.bind_eq_some_iff.mp ha
  exact (insert_spec hi).2

/-- A successful build adds no more fences than any checked load-guard
placement for the same whole thread, even if that alternative cannot encode. -/
theorem build_minimal {m : Sys α} {q bytes p r} (h : build m = some (q,bytes))
    (src : thread m = some p) (alt : Inserts p r) (ok : scan .clean (r.map TOp.basic)) :
    q.length - p.length ≤ r.length - p.length := by
  have hi := (build_spec h).1
  simp [repair,src] at hi
  exact Nat.sub_le_sub_right (insert_minimal hi alt ok) _

theorem build_sc {c d : Cfg} (src : Th → Sys Unit) (image : Th → List UInt8)
    (h : ∀ t ∈ c.ths, t.buf = [] ∧ ∃ q, build (src t) = some (q,image t) ∧ t.prog = q.map TOp.basic)
    (fin : Final d) : Reach c d ↔ Runs c d := by
  apply TsoCheck.admitted_sc image _ fin
  intro t ht
  obtain ⟨empty,q,hq,eq⟩ := h t ht
  exact ⟨empty,eq.symm ▸ (build_spec hq).2.2⟩

end FormLang.Sys.Tso.SC.Repair
