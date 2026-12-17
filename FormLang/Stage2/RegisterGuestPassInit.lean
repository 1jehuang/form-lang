import FormLang.Stage2.RegisterGuestPassMode
import FormLang.Stage2.RegisterGuestPassReserve

/-! Execute VINIT before the first label. The single four-word record and
    all `10 + target` fences are part of the postcondition, even if the
    body later proves invalid. The empty vector list never reaches them. -/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Names Token vectors)
open NamedControl (MarkedRow erase)
open SelfHost

variable {d : Dict} {ns vs : Names} {rs : List MarkedRow} {r : MarkedRow} {s t : St}

private def init (s : St) :=
  let u := setReg (setReg (setReg s R.op 16) R.left 0) R.item 0
  setReg u R.link (10 + s.regs R.target)

private theorem init_edge (nz : s.regs R.target ≠ 0) : Run B.vector_init s B.reserve (init s) := by
  refine Run.no (decide_eq_false nz) ?_
  iterate 4 refine Run.assign ?_
  exact Run.jump (l := .reserve) Run.refl

private theorem init_post (h : Loop d true ns vs (lf :: lines rs) s) (nonempty : vs ≠ [])
    (out : Reserved (init s) t) : ReadyBody d ns vs rs t := by
  obtain ⟨target, pc, cursor⟩ := h.vector rfl
  have f := h.fields
  have bound : vs.length ≤ 16 := f.symbols.bank.2.1
  have endCode : (init s).regs R.pc + 4*(init s).regs R.link ≤ 524285 := by
    change s.regs R.pc + 4*(10+s.regs R.target) ≤ 524285
    omega
  have keep (i : Nat) (high : 1500000 ≤ i) : t.mem i = s.mem i := by
    refine out.same i (.inr ?_) (.inr (by omega))
    change s.regs R.cursor + 4 ≤ i
    omega
  have status := out.status endCode (show 524287 < s.regs R.cursor by omega)
  have p : t.regs R.p = s.regs R.p := out.p
  have low : 1500012 ≤ s.regs R.p := by rw [h.p, position]; omega
  have atLF : t.regs R.p = lastLF ns vs := by
    rw [p, h.p, lastLF, ite_eq_right nonempty, position, ite_eq_left rfl]; omega
  refine ⟨f.symbols.frame (fun i lo _ => keep i (by omega)), ?_,
    f.keys.transport (.refl _) (fun i lo _ => keep i lo), status.1.trans f.split,
    status.2.trans f.total, out.count.trans h.count, atLF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hit
    have := (f.symbols.bounds x hit).1
    exact (keep _ (by omega)).trans (f.labels _ hit)
  · rw [p]
    exact f.tape.frame (fun i lo _ => keep i (by omega))
  · rw [p, keep _ (by omega)]
    exact f.stop
  · rw [p]; exact f.room
  · rw [out.pc, slots, ite_eq_right nonempty]
    change s.regs R.pc + 4*(10+s.regs R.target) = _
    rw [pc, target]
  · rw [out.gap, ite_eq_left (show (init s).regs R.op = 16 from rfl)]
  · rw [out.cursor, vinit, ite_eq_right nonempty]
    change s.regs R.cursor + 4 = 1048576 + 4
    rw [cursor]
  · have record : At t.mem (s.regs R.cursor) [16, s.regs R.target, 0, 0] := out.record
    rw [cursor, target] at record
    rwa [vinit, ite_eq_right nonempty]
  · have code : At t.mem (s.regs R.pc) (fences (10+s.regs R.target)) := out.code
    rw [pc, target] at code
    rwa [slots, ite_eq_right nonempty]

theorem vector_init (h : Loop d true ns vs (lf :: lines rs) s) (nonempty : vs ≠ []) :
    ∃ u, Run B.vector_init s B.next_line u ∧ ReadyBody d ns vs rs u := by
  obtain ⟨target, pc, cursor⟩ := h.vector rfl
  have bound : vs.length ≤ 16 := h.fields.symbols.bank.2.1
  have nz : s.regs R.target ≠ 0 := by rw [target]; simpa using nonempty
  have line : s.mem (s.regs R.p) = 10 := h.fields.tape.1.code
  obtain ⟨u, run, out⟩ := reserve (s := init s) line
    (show 0 < 10+s.regs R.target by omega)
    (show s.regs R.pc + 4*(10+s.regs R.target-1) < 75536 by omega)
    (show s.regs R.pc + 4*(10+s.regs R.target) ≤ s.regs R.cursor by omega)
  exact ⟨u, (init_edge nz).trans run, init_post h nonempty out⟩

theorem second_list (h : Loop d false [] ns (lf :: lines (r :: rs)) s)
    (ok : NamedVector.Bank ns vs) (nonempty : vs ≠ []) (spell : erase r = NamedVector.vectorHeader vs) :
    ∃ u, Run B.program s B.next_line u ∧ ReadyBody d ns vs rs u := by
  cases r with
  | nil => simp [erase, NamedVector.vectorHeader] at spell
  | cons t ts =>
    obtain ⟨u, edge, beginList⟩ := vector_start h (vector_header spell)
    change t.1 :: erase ts = Token.name vectors :: vs.map Token.name at spell
    obtain ⟨v, run, out⟩ := read_list beginList (ys := vs) (List.cons.inj spell).2 ok
    obtain ⟨w, emit, done⟩ := vector_init out nonempty
    exact ⟨w, edge.trans (run.trans emit), done⟩

theorem bad_vector (h : Loop d false [] ns (lf :: lines (r :: rs)) s)
    (selected : Selected (r :: rs)) (clean : Clean r)
    (bad : ¬∃ vs, erase r = NamedVector.vectorHeader vs ∧ NamedVector.Bank ns vs ∧ vs ≠ []) :
    Rejected B.program s := by
  cases r with
  | nil => exact False.elim selected
  | cons t ts =>
    obtain ⟨u, edge, beginList⟩ := vector_start h selected
    refine Rejected.prepend ?_ edge
    cases ts with
    | nil =>
      obtain ⟨v, run, last⟩ := beginList.exit
      have zero : v.regs R.target = 0 := (last.vector rfl).1
      exact ⟨v, run.trans (Run.yes (l := .halt) (decide_eq_true zero) Run.refl),
        last.fields.split, last.fields.total⟩
    | cons a ts =>
      change ∀ k ∈ t.1 :: erase (a :: ts), Lexeme k at clean
      refine bad_list beginList (List.forall_mem_cons.mp clean).2 ?_
      rintro ⟨vs, spell, valid⟩
      refine bad ⟨vs, ?_, valid, ?_⟩
      · have first : t.1 = .name vectors := selected.1
        change t.1 :: erase (a :: ts) = Token.name vectors :: vs.map Token.name
        rw [first, spell]
      · rintro rfl; simp [erase] at spell

end FormLang.Stage2.RegisterGuest.Pass
