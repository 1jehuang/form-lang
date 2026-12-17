import FormLang.Stage2.RegisterGuestPassList

/-! Connect the scanner contract at `declaration` to the first declaration
    list. The first keyword and its gap are both tested. A successful
    first list need not have any scalar names yet. -/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Names Token header registers)
open NamedControl (Marked MarkedRow gap erase)

theorem lines_cons (r : MarkedRow) (rs : List MarkedRow) :
    lines (r :: rs) = r ++ lf :: lines rs := by simp [lines]

variable {d : Dict} {s : St} {rs : List MarkedRow} {hd ts : MarkedRow} {t : Marked} {ns : Names}

private theorem cleared (h : ReadyRows d rs s) : Symbols d [] [] s.mem := by
  refine ⟨by simp [NamedParse.Table], by simp [NamedVector.Bank], ?_, h.table.aligned,
    h.table.unique, by simp, ?_⟩
  · intro x hit
    obtain ⟨lo, hi⟩ := h.table.bounds _ hit
    exact ⟨lo, Nat.le_trans hi h.heap⟩
  · intro x hit
    rw [(h.table.clear _ hit).1, NamedVector.tag_zero.mpr (by simp)]

private theorem prepared (h : ReadyRows d (hd :: rs) s) :
    Fields d [] [] (hd ++ lf :: lines rs) (s.regs R.p) s.mem := by
  rw [h.p, ← lines_cons]
  exact ⟨cleared h, fun x hit => (h.table.clear _ hit).2, h.keys, h.split, h.total,
    h.tape, by rw [← h.cursor, h.stop], by rw [← h.cursor]; exact h.room⟩

private theorem first (h : ReadyRows d ((t :: ts) :: rs) s) :
    (s.mem (s.regs R.p) = s.mem 1500000 ↔ t.1 = .name registers) ∧
    (s.mem (s.regs R.p+1) = 0 ↔ t.2 = false) := by
  have fields := prepared h
  rw [List.cons_append] at fields
  have token := fields.tape.1
  rw [h.keys.registers, token.gap]
  refine ⟨fields.symbols.token_eq token h.keys.registers_ne, ?_⟩
  cases t.2 <;> decide

private theorem begin_run (h : ReadyRows d ((t :: ts) :: rs) s)
    (key : t.1 = .name registers) (g : t.2 = false) :
    ∃ u, Run B.declaration s B.register_list u ∧ Loop d false [] [] (ts ++ lf :: lines rs) u := by
  have fields := prepared h
  rw [List.cons_append] at fields
  obtain ⟨word, blank⟩ := first h
  refine ⟨setReg (setReg s R.p (s.regs R.p+3)) R.count 0, ?_, fields.tail, ?_, rfl, by simp⟩
  · exact Run.no (decide_eq_false (not_not_intro (word.mpr key)))
      (Run.no (decide_eq_false (not_not_intro (blank.mpr g))) (Run.assign (Run.assign (Run.label Run.refl))))
  · change s.regs R.p + 3 = _
    rw [h.p]; rfl

/-- The actual first list, including the fall-through on its LF. -/
theorem first_list (h : ReadyRows d (hd :: rs) s) (ok : NamedParse.Table ns)
    (g : gap hd = false) (spell : erase hd = header ns) :
    ∃ u, Run B.declaration s B.program u ∧ Loop d false [] ns (lf :: lines rs) u := by
  cases hd with
  | nil => simp [erase, header] at spell
  | cons t ts =>
    change t.1 :: erase ts = Token.name registers :: ns.map Token.name at spell
    obtain ⟨key, tail⟩ := List.cons.inj spell
    obtain ⟨u, pre, initial⟩ := begin_run h key g
    obtain ⟨v, run, out⟩ := read_list initial tail ok
    exact ⟨v, pre.trans run, out⟩

private theorem bad_key (word : s.mem (s.regs R.p) ≠ s.mem 1500000) :
    Run B.declaration s B.halt s := Run.yes (l := .halt) (decide_eq_true word) Run.refl

theorem no_rows (h : ReadyRows d [] s) : Rejected B.declaration s := by
  have nil : s.mem (s.regs R.p) = 0 := by
    rw [h.p, show 1500012 = s.regs R.cursor from h.cursor.symm, h.stop]
  refine ⟨s, bad_key ?_, h.split, h.total⟩
  rw [nil, h.keys.registers]
  exact Ne.symm h.keys.registers_ne

theorem bad_first (h : ReadyRows d (hd :: rs) s) (clean : Clean hd)
    (bad : ¬∃ ns, gap hd = false ∧ erase hd = header ns ∧ NamedParse.Table ns) :
    Rejected B.declaration s := by
  cases hd with
  | nil =>
    have code : s.mem (s.regs R.p) = 10 := (prepared h).tape.1.code
    have low := (h.table.bounds _ h.keys.registers_ne).1
    exact ⟨s, bad_key (by rw [code, h.keys.registers]; omega), h.split, h.total⟩
  | cons t ts =>
    obtain ⟨key, blank⟩ := first h
    by_cases reg : t.1 = .name registers
    · by_cases g : t.2 = false
      · obtain ⟨u, run, initial⟩ := begin_run h reg g
        change ∀ a ∈ t.1 :: erase ts, Lexeme a at clean
        refine Rejected.prepend (bad_list initial (List.forall_mem_cons.mp clean).2 ?_) run
        rintro ⟨ns, spell, ok⟩
        refine bad ⟨ns, g, ?_, ok⟩
        change t.1 :: erase ts = Token.name registers :: ns.map Token.name
        rw [reg, spell]
      · exact ⟨s, Run.no (decide_eq_false (not_not_intro (key.mpr reg)))
          (Run.yes (l := .halt) (decide_eq_true (mt blank.mp g)) Run.refl), h.split, h.total⟩
    · exact ⟨s, bad_key (mt key.mp reg), h.split, h.total⟩

end FormLang.Stage2.RegisterGuest.Pass
