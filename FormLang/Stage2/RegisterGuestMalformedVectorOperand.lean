import FormLang.Stage2.RegisterGuestMalformedVectorDirect

/-!
# Refusing a non-load right side in the running vector assembler

The operator tests apply only after a declared vector source. For a shift,
the next physical cell must repeat the byte with zero gap. Broadcasts test
the LF even before entering the scalar expression interpreter.
-/
namespace FormLang.Stage2.RegisterGuest.MalformedVector
open NamedControl (MarkedRow)
open NamedParse (Bytes Names)
open NamedVector (rhsTokens)
open VectorExec
open Simd (Bin)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow} {g : Bool}
  {dst x : Fin vs.length}

private theorem unknown (miss : ∀ f, s.regs R.ch ≠ byte f) : Denied B.vector_binary s := by
  let t := [22,23,24,25,26,27,28,29].foldl (fun u v => setReg u R.op v) s
  refine ⟨t,?_,rfl⟩
  refine Run.assign (Run.no (decide_eq_false (miss .add)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .sub)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .mul)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .band)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .bor)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .bxor)) ?_)
  refine Run.assign (Run.no (decide_eq_false (miss .shl)) ?_)
  exact Run.assign (Run.yes (l := .halt) (decide_eq_true (miss .shr)) Run.refl)

private theorem shift_source (f : Bin) (h : Input d ns vs s.mem (s.regs R.p+3) ts)
    (ch : s.regs R.ch = byte f)
    (bad : ∀ (i : Fin vs.length) j, ts ≠ [(.sym (byte f),false),(.name (vs.get i),j)]) :
    Denied B.shift s := by
  by_cases same : s.mem (s.regs R.p+3) = s.regs R.ch
  · by_cases tight : s.mem (s.regs R.p+3+1) = 0
    · obtain ⟨g,us,rfl⟩ := ExprExec.Malformed.punctuation h.sym h.tape (same.trans ch)
        (by cases f <;> decide) (by cases f <;> decide)
      have zero : g.toNat = 0 := h.tape.1.gap.symm.trans tight
      have : g = false := by cases g <;> first | rfl | contradiction
      subst g
      refine Denied.before (shift same tight) rfl (last_source false h.tail ?_)
      intro i j eq
      exact bad i j (by rw [eq])
    · exact ⟨_,Run.assign (Run.no (decide_eq_false (not_not_intro same))
        (Run.yes (l := .halt) (decide_eq_true tight) Run.refl)),rfl⟩
  · exact ⟨_,Run.assign (Run.yes (l := .halt) (decide_eq_true same) Run.refl),rfl⟩

private theorem binary_bad (h : Input d ns vs s.mem (s.regs R.p) ts)
    (ch : s.regs R.ch = s.mem (s.regs R.p))
    (bad : Bad ns vs dst ((.name (vs.get x),g) :: ts)) : Denied B.vector_binary s := by
  by_cases known : ∃ f, s.regs R.ch = byte f
  · obtain ⟨f,hit⟩ := known
    obtain ⟨a,us,rfl⟩ := ExprExec.Malformed.punctuation h.sym h.tape (ch.symm.trans hit)
      (by cases f <;> decide) (by cases f <;> decide)
    have path := decode f hit
    by_cases dbl : doubled f = true
    · rw [ite_eq_left dbl] at path
      refine Denied.before path rfl (shift_source f h.tail hit ?_)
      rintro y j rfl
      refine bad (.bin f x y) ?_ (fun _ => rfl)
      rw [rhsTokens,signs,ite_eq_left dbl]; rfl
    · rw [ite_eq_right dbl] at path
      refine Denied.before path rfl (last_source false h.tail ?_)
      rintro y j rfl
      refine bad (.bin f x y) ?_ ?_
      · rw [rhsTokens,signs,ite_eq_right dbl]; rfl
      · rw [shift_eq]; exact fun eq => False.elim (dbl eq)
  · exact unknown fun f hit => known ⟨f,hit⟩

private theorem operator_bad (h : Input d ns vs s.mem (s.regs R.p+3) ts)
    (bad : Bad ns vs dst ((.name (vs.get x),g) :: ts)) : Denied B.vector_operator s := by
  have more : s.mem (s.regs R.p+3) ≠ 10 := by
    intro line
    rw [h.ended line] at bad
    exact bad (.mov x) rfl (fun _ => rfl)
  let a := setReg s R.left (s.mem (s.regs R.name+3) - 33)
  let b := setReg (setReg a R.p (s.regs R.p+3)) R.ch (s.mem (s.regs R.p+3))
  let t := setReg (setReg b R.op 17) R.item 0
  have path : Run B.vector_operator s B.vector_binary t := by
    iterate 5 refine Run.assign ?_
    exact Run.no (decide_eq_false more) Run.refl
  exact Denied.before path rfl (binary_bad h rfl bad)

private theorem broadcast_name {x : Bytes}
    (h : Input d ns vs s.mem (s.regs R.p) ((.name x,g) :: ts))
    (bad : Bad ns vs dst ((.name x,g) :: ts)) : Denied B.scalar_value s := by
  by_cases line : s.mem (s.regs R.p+3) = 10
  · have missing : x ∉ ns := by
      intro mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      rw [h.tail.ended line] at bad
      exact bad (.reg i) rfl (fun _ => rfl)
    have path : Run B.scalar_value s B.expression (setReg s R.mode 6) :=
      Run.no (decide_eq_false (not_not_intro line)) (Run.assign (Run.jump (l := .expression) Run.refl))
    exact Denied.before path rfl (expr_bad_start h.sym h.tape.1 missing)
  · exact ⟨_,Run.yes (l := .halt) (decide_eq_true line) Run.refl,rfl⟩

private theorem unexpected (noLoad : s.regs R.name ≠ 91) (noInv : s.regs R.name ≠ 126)
    (noLit : s.regs R.name ≠ 1) (low : s.regs R.name < 2000000) : Denied rhs s := by
  refine ⟨s,Run.no (decide_eq_false noLoad) (Run.no (decide_eq_false noInv) ?_),rfl⟩
  exact Run.no (decide_eq_false noLit) (Run.yes (l := .halt) (decide_eq_true low) Run.refl)

/-- A malformed non-load RHS halts without writing even scratch memory.
The only expression entry possible here starts with an undeclared name. -/
theorem direct (h : Input d ns vs s.mem (s.regs R.p) ts)
    (name : s.regs R.name = s.mem (s.regs R.p)) (noLoad : s.regs R.name ≠ 91)
    (bad : Bad ns vs dst ts) : Denied rhs s := by
  cases ts with
  | nil =>
    have val : s.regs R.name = 10 := name.trans h.tape.1.code
    exact unexpected noLoad (by omega) (by omega) (by omega)
  | cons tok ts =>
    obtain ⟨tok,g⟩ := tok
    cases tok with
    | eol => exact False.elim (h.clean _ (.head _) rfl)
    | sym c =>
      have code : s.regs R.name = c := name.trans h.tape.1.code
      by_cases inv : c = 126
      · subst inv
        have path : Run rhs s B.complement s := Run.no (decide_eq_false noLoad)
          (Run.yes (l := .complement) (decide_eq_true code) Run.refl)
        refine Denied.before path rfl (last_source true h.tail ?_)
        rintro y j rfl
        exact bad (.complement y) rfl (fun _ => rfl)
      · have ok : 32 < c ∧ c ≤ 127 := h.tape.1.ok
        exact unexpected noLoad (by omega) (by omega) (by omega)
    | lit v =>
      have more : s.mem (s.regs R.p+3) ≠ 10 := by
        intro line
        rw [h.tail.ended line] at bad
        exact bad (.lit ⟨v,h.tape.1.ok⟩) rfl (fun _ => rfl)
      exact ⟨_,(literal (name.trans h.tape.1.code)).trans
        (Run.yes (l := .halt) (decide_eq_true more) Run.refl),rfl⟩
    | name y =>
      have high : 2000000 ≤ s.regs R.name := by
        rw [name,h.tape.1.name.1]; exact (h.sym.bounds _ h.tape.1.name.2).1
      by_cases low : s.mem (s.regs R.name + 3) < 33
      · exact Denied.before (scalar high low) rfl (broadcast_name h bad)
      · have field := Nat.le_of_not_lt low
        refine Denied.before (vector high field) rfl ?_
        rw [name,h.tape.1.name.1] at field
        obtain ⟨i,hit,_⟩ := (h.sym.lookup_vector h.tape.1.name.2).mp field
        rw [(NamedParse.resolve_iff h.sym.bank.1 y i).mp hit] at bad
        exact operator_bad h.tail bad

end FormLang.Stage2.RegisterGuest.MalformedVector
