import FormLang.Stage2.RegisterGuestLine
import FormLang.Stage2.RegisterGuestExprScalarHead
import FormLang.Stage2.RegisterGuestVectorStart

/-!
# The actual statement checks of registers.form

Start on the previous LF. The next word, the gap flag, then (only for
names) the token after it select the instruction. In particular a label
wins over a keyword, and a store does not inspect a destination home.
-/
namespace FormLang.Stage2.RegisterGuest.Dispatch
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost

variable {s : St}

abbrev pos (s : St) := s.regs R.p + 3
abbrev tag (s : St) := s.mem (pos s)

def read (s : St) := setReg (setReg s R.p (pos s)) R.name (tag s)
def start (s : St) := setReg (read s) R.tmp (s.regs R.count)

structure Line (s : St) : Prop where
  lf : s.mem (s.regs R.p) = 10
  room : s.regs R.pc < 75536

theorem finish (h : Line s) (stop : tag s = 0) : Run B.next_line s B.finish (read s) := by
  refine Run.no (decide_eq_false (not_not_intro h.lf)) (Run.assign ?_)
  refine Run.no (decide_eq_false (Nat.not_le.mpr h.room)) (Run.assign ?_)
  exact Run.yes (l := .finish) (decide_eq_true stop) Run.refl

theorem full (lf : s.mem (s.regs R.p) = 10) (limit : 75536 ≤ s.regs R.pc) :
    Run B.next_line s B.halt (setReg s R.p (pos s)) := by
  refine Run.no (decide_eq_false (not_not_intro lf)) (Run.assign ?_)
  exact Run.yes (l := .halt) (decide_eq_true limit) Run.refl

theorem dispatch (h : Line s) (more : tag s ≠ 0) (tight : s.mem (pos s + 1) = 0) :
    Run B.next_line s B.dispatch (read s) := by
  refine Run.no (decide_eq_false (not_not_intro h.lf)) (Run.assign ?_)
  refine Run.no (decide_eq_false (Nat.not_le.mpr h.room)) (Run.assign ?_)
  exact Run.no (decide_eq_false more) (Run.no (decide_eq_false (not_not_intro tight)) Run.refl)

theorem store_edge (h : Line s) (bracket : tag s = 91) (tight : s.mem (pos s + 1) = 0) :
    Run B.next_line s B.store_address (start s) := by
  refine (dispatch h (by omega) tight).trans (Run.assign ?_)
  exact Run.yes (l := .store_address) (decide_eq_true bracket) Run.refl

structure Name (s : St) : Prop extends Line s where
  high : 2000000 ≤ tag s
  tight : s.mem (pos s + 1) = 0

theorem name (h : Name s) : Run B.next_line s (B.dispatch.drop 3) (start s) := by
  have := h.high
  refine (dispatch h.toLine (by omega) h.tight).trans (Run.assign ?_)
  refine Run.no (decide_eq_false (show tag s ≠ 91 by omega)) ?_
  exact Run.no (decide_eq_false (Nat.not_lt.mpr h.high)) Run.refl

theorem label (h : Name s) (colon : s.mem (pos s + 3) = 58) :
    Run B.next_line s B.label (start s) :=
  (name h).trans (Run.yes (l := .label) (decide_eq_true colon) Run.refl)

theorem jump (h : Name s) (other : s.mem (pos s + 3) ≠ 58) (go : tag s = s.mem 1500006) :
    Run B.next_line s B.jump (start s) :=
  (name h).trans (Run.no (decide_eq_false other) (Run.yes (l := .jump) (decide_eq_true go) Run.refl))

theorem condition (h : Name s) (other : s.mem (pos s + 3) ≠ 58) (go : tag s ≠ s.mem 1500006)
    (test : tag s = s.mem 1500003) : Run B.next_line s B.condition (start s) := by
  refine (name h).trans (Run.no (decide_eq_false other) (Run.no (decide_eq_false go) ?_))
  exact Run.yes (l := .condition) (decide_eq_true test) Run.refl


structure Home (s : St) : Prop extends Name s where
  other : s.mem (pos s + 3) ≠ 58
  go : tag s ≠ s.mem 1500006
  test : tag s ≠ s.mem 1500003

theorem home (h : Home s) : Run B.next_line s (B.dispatch.drop 6) (start s) := by
  refine (name h.toName).trans (Run.no (decide_eq_false h.other) ?_)
  exact Run.no (decide_eq_false h.go) (Run.no (decide_eq_false h.test) Run.refl)

theorem unknown (h : Home s) (field : s.mem (tag s + 3) = 0) :
    Run B.next_line s B.halt (start s) :=
  (home h).trans (Run.yes (l := .halt) (decide_eq_true field) Run.refl)

theorem vector (h : Home s) (field : 33 ≤ s.mem (tag s + 3)) :
    Run B.next_line s B.vector_assignment (start s) := by
  have pos : s.mem (tag s + 3) ≠ 0 := by omega
  exact (home h).trans (Run.no (decide_eq_false pos)
    (Run.yes (l := .vector_assignment) (decide_eq_true field) Run.refl))

theorem scalar (h : Home s) {r : Nat} (field : s.mem (tag s + 3) = r + 1) (low : r < 32) :
    Run B.next_line s B.assignment (assignStart (start s) r) := by
  have nz : s.mem (tag s + 3) ≠ 0 := by omega
  have small : ¬ 33 ≤ s.mem (tag s + 3) := by omega
  have eq : s.mem (tag s + 3) - 1 = r := by omega
  refine (home h).trans (Run.no (decide_eq_false nz) (Run.no (decide_eq_false small) ?_))
  rw [← eq]
  exact Run.assign (Run.assign (Run.assign (Run.jump (l := .assignment) Run.refl)))

theorem vector_edge {d : Dict} {ns vs : Names} {ts : MarkedRow}
    (a : NamedVector.Action ns.length vs.length) (h : Line s) (sym : Symbols d ns vs s.mem)
    (keys : Keys d s.mem) (tape : Tape d s.mem (pos s) (ts ++ [lf]))
    (form : NamedVector.Form ns vs ts (.vector a)) : Run B.next_line s (vectorStart a) (start s) := by
  obtain ⟨tight,store|assign⟩ := vector_head a sym keys tape form
  · rw [store.2]; exact store_edge h store.1 tight
  · obtain ⟨hi,colon,go,test,field,edge⟩ := assign
    rw [edge]; exact vector ⟨⟨h,hi,tight⟩,colon,go,test⟩ field

/-- Label lines are the sole lines which write back to the trie. -/
def bind (s : St) (x : Nat) := setReg (store (start s) (x + 4) (s.regs R.pc)) R.p (pos s + 6)

theorem bind_label (h : Name s) (colon : s.mem (pos s + 3) = 58)
    (gap : s.mem (pos s + 4) = 0) (unused : s.mem (tag s + 4) = 0) :
    Run B.next_line s B.next_line (bind s (tag s)) := by
  refine (label h colon).trans (Run.no (decide_eq_false (not_not_intro gap)) ?_)
  refine Run.no (decide_eq_false (not_not_intro unused)) ?_
  exact Run.store (Run.assign (Run.jump (l := .next_line) Run.refl))

theorem duplicate (h : Name s) (colon : s.mem (pos s + 3) = 58)
    (gap : s.mem (pos s + 4) = 0) (used : s.mem (tag s + 4) ≠ 0) :
    Run B.next_line s B.halt (start s) := by
  refine (label h colon).trans (Run.no (decide_eq_false (not_not_intro gap)) ?_)
  exact Run.yes (l := .halt) (decide_eq_true used) Run.refl

end FormLang.Stage2.RegisterGuest.Dispatch
