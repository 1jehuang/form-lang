import FormLang.Stage2.RegisterGuestPassFirst

/-!
# `vectors` is a contextual keyword

The lookahead reads the next nonempty row, if any. Neither `vectors:`
nor `vectors = ...` consumes a vector declaration. The first comparison
short-circuits at the terminator, so memory past it is unrestricted.
-/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Names Row Token vectors)
open NamedControl (Marked MarkedRow erase)
open SelfHost.Stage1

def VectorStart : Row → Prop
  | [] => False
  | t :: ts => t = .name vectors ∧ ts.head? ≠ some (.sym 61) ∧ ts.head? ≠ some (.sym 58)

def Selected : List MarkedRow → Prop
  | [] => False
  | r :: _ => VectorStart (erase r)

private def Gate (s : St) := s.mem (s.regs R.p+3) = s.mem 1500009 ∧
    s.mem (s.regs R.p+6) ≠ 61 ∧ s.mem (s.regs R.p+6) ≠ 58

variable {d : Dict} {s : St} {rs : List MarkedRow} {r ts rest : MarkedRow} {t : Marked}
  {ns vs : Names} {m : Nat → Nat} {p : Nat}

private theorem look (h : Symbols d ns vs m) (tape : Tape d m p (ts ++ lf :: rest))
    (c : Nat) (small : 32 < c ∧ c ≤ 127) : m p = c ↔ (erase ts).head? = some (.sym c) := by
  cases ts with
  | nil =>
    have code : m p = 10 := tape.1.code
    simp [erase, code, show 10 ≠ c by omega]
  | cons u us =>
    rw [List.cons_append] at tape
    have ok := tape.1.ok
    rw [tape.1.code]
    simp only [erase, List.map_cons, List.head?_cons, Option.some.injEq]
    cases eq : u.1 with
    | name x =>
      rw [eq] at ok
      have low := (h.bounds x ok).1
      simp [tag, show d x ≠ c by omega]
    | lit => simp [tag, show 1 ≠ c by omega]
    | sym => simp [tag]
    | eol => simp [tag, show 10 ≠ c by omega]

private theorem gate_iff (h : Loop d false [] ns (lf :: lines rs) s) : Gate s ↔ Selected rs := by
  have f := h.fields.tail
  have keys := f.keys
  rw [Gate, keys.vectors]
  cases rs with
  | nil =>
    have stop : s.mem (s.regs R.p+3) = 0 := f.stop
    simp [stop, Selected, Ne.symm keys.vectors_ne]
  | cons r rs =>
    rw [lines_cons] at f
    cases r with
    | nil =>
      have code : s.mem (s.regs R.p+3) = 10 := f.tape.1.code
      have low := (f.symbols.bounds _ keys.vectors_ne).1
      simp [code, Selected, VectorStart, erase, show 10 ≠ d vectors by omega]
    | cons t ts =>
      rw [List.cons_append] at f
      have first := f.symbols.token_eq f.tape.1 keys.vectors_ne
      have eq := look f.symbols f.tape.2 61 (by decide)
      have colon := look f.symbols f.tape.2 58 (by decide)
      change _ ∧ s.mem (s.regs R.p+3+3) ≠ 61 ∧ s.mem (s.regs R.p+3+3) ≠ 58 ↔ _
      simp only [first, ne_eq, eq, colon]
      rfl

private def setup (s : St) :=
  setReg (setReg (setReg s R.pc 10000) R.cursor 1048576) R.gap 10000

private theorem program (s : St) : Run B.program s B.vectors (setup s) :=
  Run.assign (Run.assign (Run.assign Run.refl))

private theorem scalar_edge (miss : ¬Gate s) : Run B.program s B.scalar_only (setup s) := by
  refine (program s).trans ?_
  by_cases first : s.mem (s.regs R.p+3) = s.mem 1500009
  · refine Run.no (decide_eq_false (not_not_intro first)) ?_
    by_cases eq : s.mem (s.regs R.p+6) = 61
    · exact Run.yes (l := .scalar_only) (decide_eq_true eq) Run.refl
    · have colon : s.mem (s.regs R.p+6) = 58 := by
        by_cases c : s.mem (s.regs R.p+6) = 58
        · exact c
        · exact False.elim (miss ⟨first,eq,c⟩)
      exact Run.no (decide_eq_false eq) (Run.yes (l := .scalar_only) (decide_eq_true colon) Run.refl)
  · exact Run.yes (l := .scalar_only) (decide_eq_true first) Run.refl

theorem scalar_only (h : Loop d false [] ns (lf :: lines rs) s) (miss : ¬Selected rs)
    (nonempty : ns ≠ []) : ∃ u, Run B.program s B.next_line u ∧ ReadyBody d ns [] rs u := by
  have count : s.regs R.count ≠ 0 := by rw [h.count]; simpa [scalars] using nonempty
  have f := h.fields
  refine ⟨setup s, (scalar_edge (mt (gate_iff h).mp miss)).trans
    (Run.no (decide_eq_false count) (Run.label Run.refl)), f.symbols, f.labels, f.keys,
    f.split, f.total, h.count, ?_, f.tape, f.stop, f.room, rfl, rfl, rfl, At_nil _ _, At_nil _ _⟩
  change s.regs R.p = _
  rw [h.p]
  simp [lastLF, position]; omega

theorem empty_scalar (h : Loop d false [] [] (lf :: lines rs) s) (miss : ¬Selected rs) :
    Rejected B.program s := by
  have zero : s.regs R.count = 0 := h.count
  exact ⟨_, (scalar_edge (mt (gate_iff h).mp miss)).trans
    (Run.yes (l := .halt) (decide_eq_true zero) Run.refl), h.fields.split, h.fields.total⟩

theorem vector_start (h : Loop d false [] ns (lf :: lines ((t :: ts) :: rs)) s)
    (selected : Selected ((t :: ts) :: rs)) :
    ∃ u, Run B.program s B.vector_list u ∧ Loop d true ns [] (ts ++ lf :: lines rs) u := by
  obtain ⟨first, eq, colon⟩ := (gate_iff h).mpr selected
  have f := h.fields.tail
  rw [lines_cons, List.cons_append] at f
  refine ⟨setReg (setReg (setup s) R.p (s.regs R.p+6)) R.target 0, (program s).trans ?_,
    f.tail, ?_, h.count, fun _ => ⟨rfl,rfl,rfl⟩⟩
  · exact Run.no (decide_eq_false (not_not_intro first)) (Run.no (decide_eq_false eq)
      (Run.no (decide_eq_false colon) (Run.assign (Run.assign (Run.label Run.refl)))))
  · change s.regs R.p + 6 = _
    rw [h.p]
    simp [position]; omega

theorem vector_header (spell : erase r = NamedVector.vectorHeader vs) : Selected (r :: rs) := by
  rw [Selected, spell]
  cases vs <;> simp [VectorStart, NamedVector.vectorHeader]

end FormLang.Stage2.RegisterGuest.Pass
