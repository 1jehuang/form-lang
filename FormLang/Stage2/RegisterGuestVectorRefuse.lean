import FormLang.Stage2.RegisterGuestVector
import FormLang.Stage2.RegisterGuestDispatch
import FormLang.Stage2.RegisterGuestExprRefuse
import FormLang.Stage2.RegisterGuestExprScalarEdges

/-!
# Vector refusal in the running register assembler

A valid spelling can exhaust the scalar operand budget, fail the direct
literal span check, run out of slots, or reach the next LF with no room.
The reservation path can already have stored a record and some slots.
Only the two publication words are claimed unchanged. The address checks
here are assembly-time guards, not runtime assumptions about SIMD memory.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedParse (Names Row expression)
open NamedControl (MarkedRow erase)
open NamedScalar (Expr)
open NamedVector (Action Rhs Stmt Form Spells rhsTokens checkAddress literalOK)
open VectorExec

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St}

namespace VectorRefusal

private def Refused (start : Cursor) (s : St) : Prop :=
  ∃ t, Run start s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

private theorem before {p q : Cursor} (path : Run p s q t)
    (same : ∀ i, 75672 ≤ i → t.mem i = s.mem i) (stop : Refused q t) : Refused p s := by
  obtain ⟨_,run,split,total⟩ := stop
  exact ⟨_,path.trans run,split.trans (same _ (by decide)),total.trans (same _ (by decide))⟩

/-- The bad-LF guard precedes the record. On a real LF use the exact
prefix left by `slot`, even when the very first slot cannot be written. -/
private theorem slot_over (clo : 1048576 ≤ s.regs R.cursor) (cap : s.regs R.pc < 75672)
    (slots : 0 < s.regs R.link ∧ s.regs R.link ≤ 8)
    (over : 75536 ≤ s.regs R.pc + 4*(s.regs R.link-1)) : Refused B.reserve s := by
  by_cases line : s.mem (s.regs R.p) = 10
  · obtain ⟨k,t,run,out,short,_⟩ := reserve_over line slots.1 over (by omega)
    exact ⟨t,run,out.status (by omega) (by omega)⟩
  · exact ⟨s,reserve_bad line,rfl,rfl⟩

/-- The setup completed with room. The last reserved slot might fit,
in which case the guest tests the incremented PC on the next LF. -/
private theorem after_setup (env : Env d ns vs s) (a : Action ns.length vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000)
    (name : s.regs R.name = s.mem (s.regs R.p))
    (room : s.regs R.pc + 4*a.setup.code.length < 75536) (valid : a.ok = true)
    (over : 75536 ≤ s.regs R.pc + 4*(Stmt.vector a).width) : Refused (vectorStart a) s := by
  by_cases last : s.regs R.pc + 4*((Stmt.vector a).width-1) < 75536
  · obtain ⟨t,run,out⟩ := run_last expr_operand env a tape form valid last clo chi name
    have line : t.mem (t.regs R.p) = 10 := by
      rw [out.p]; exact (Tape.append_iff.mp out.tape).2.1.code
    have full : 75536 ≤ t.regs R.pc := by
      rw [out.pc,Wire.length_words,Wire.length_stmt]; exact over
    have cap := out.pcBound
    exact ⟨_,run.trans (Dispatch.full line full),
      out.same _ (.inr (by decide)) (.inr (by omega)) (.inl (by omega)),
      out.same _ (.inr (by decide)) (.inr (by omega)) (.inl (by omega))⟩
  · obtain ⟨t,run,out⟩ := stage expr_operand env a tape form valid room name
    have cap : t.regs R.pc < 75536 := by rw [out.pc]; exact room
    have slots : 0 < a.slots ∧ a.slots ≤ 8 := by unfold Action.slots; split <;> decide
    rw [Stmt.width] at last
    refine before run (fun i hi => out.same _ (.inr (by omega)) (.inr (by omega))) ?_
    apply slot_over (by rw [out.cursor]; exact clo) (by omega) (by rw [out.link]; exact slots)
    rw [out.pc,out.link]; omega

/-- A successful operand can write a bounded suffix after its last atom.
At this point not even the first slot is available. -/
private def Full (s : St) : Prop :=
  75536 ≤ s.regs R.pc ∧ s.regs R.pc < 75672 ∧ 1048576 ≤ s.regs R.cursor

private theorem first_slot (full : Full s) (slots : 0 < s.regs R.link ∧ s.regs R.link ≤ 8) :
    Refused B.reserve s :=
  slot_over full.2.2 full.2.1 slots (Nat.le_trans full.1 (Nat.le_add_right _ _))

/-- Exactly the two forbidden literal spans. Neither a literal prefix
of a computed address nor a broadcast reaches this failure. -/
private theorem transfer_bad (bad : ¬ Guard s) : Refused B.transfer s := by
  have one : s.regs R.p = s.regs R.start + 3 := Decidable.byContradiction fun no =>
    bad fun eq => False.elim (no eq)
  have lit : s.mem (s.regs R.start) = 1 := Decidable.byContradiction fun no =>
    bad fun _ eq => False.elim (no eq)
  let v := s.mem (s.regs R.start + 2)
  have invalid : literalOK v ≠ true := fun ok => bad fun _ _ => ok
  refine ⟨setReg s R.val v,?_,rfl,rfl⟩
  refine Run.no (decide_eq_false (not_not_intro one)) ?_
  refine Run.no (decide_eq_false (not_not_intro lit)) (Run.assign ?_)
  by_cases high : v > 16777212
  · exact Run.yes (l := .halt) (decide_eq_true high) Run.refl
  have low : ¬ v < 4093 := fun h => invalid (by rw [literalOK,ite_eq_right high,ite_eq_left h])
  have mid : v < 4608 := Nat.lt_of_not_ge fun h => invalid (by
    rw [literalOK,ite_eq_right high,ite_eq_right low,decide_eq_true h])
  exact Run.no (decide_eq_false high) (Run.no (decide_eq_false low)
    (Run.yes (l := .halt) (decide_eq_true mid) Run.refl))

private def Blocked (s : St) : Prop := (¬ Guard s) ∨ (Guard s ∧ Full s)

private theorem load_exit (close : s.mem (s.regs R.p) = 93) (blocked : Blocked s) :
    Refused B.vector_load s := by
  rcases blocked with bad | ⟨ok,full⟩
  · have path : Run B.vector_load s B.transfer (setReg s R.op 20) :=
      Run.no (decide_eq_false (not_not_intro close)) (Run.assign (Run.jump (l := .transfer) Run.refl))
    exact before path (fun _ _ => rfl) (transfer_bad bad)
  · obtain ⟨_,run⟩ := load_end close ok
    exact before run (fun _ _ => rfl) (first_slot full (show 0 < 8 ∧ 8 ≤ 8 by decide))

private theorem store_exit (sym : Symbols d ns vs s.mem) (src : Fin vs.length)
    (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p + 3) = 61)
    (name : s.mem (s.regs R.p + 6) = d (vs.get src)) (blocked : Blocked s) :
    Refused B.address s := by
  rcases blocked with bad | ⟨ok,full⟩
  · obtain ⟨lo,field⟩ := home sym src name
    have hi : 33 ≤ s.mem (s.mem (s.regs R.p + 6) + 3) := by omega
    have path : Run B.address s B.transfer
        (storeSource s (s.mem (s.mem (s.regs R.p + 6) + 3) - 33)) := by
      refine Run.no (decide_eq_false (not_not_intro close)) ?_
      refine Run.no (decide_eq_false (not_not_intro eq)) (Run.assign ?_)
      refine Run.no (decide_eq_false (Nat.not_lt.mpr lo)) ?_
      exact Run.yes (l := .vector_store) (decide_eq_true hi) (Run.assign (Run.assign (Run.label Run.refl)))
    exact before path (fun _ _ => rfl) (transfer_bad bad)
  · obtain ⟨_,run⟩ := store_end sym src close eq name ok
    exact before run (fun _ _ => rfl) (first_slot full (show 0 < 8 ∧ 8 ≤ 8 by decide))

private theorem guard_bad (e : Expr ns.length true) (tape : Tape d s.mem (s.regs R.start) ts)
    (spell : erase ts = expression ns e) (pos : s.regs R.p = s.regs R.start + 3*ts.length)
    (bad : checkAddress e ≠ true) : ¬ Guard s := by
  cases e with
  | lit v =>
    obtain ⟨_,rfl⟩ := singleton spell
    intro ok
    have hit := ok pos tape.1.code
    rw [tape.1.data v.val rfl] at hit
    exact bad hit
  | _ => exact False.elim (bad rfl)

/-- Both transfers run a scalar expression. Preserve its original tokens
for the literal check and the tokens after `]` for store-source dispatch. -/
private theorem address (env : Env d ns vs s) (e : Expr ns.length true) (m : Nat)
    (mode : s.regs R.mode = m) (range : 1 ≤ m ∧ m ≤ 6) (ys : Row)
    (tape : Tape d s.mem (s.regs R.p) ts) (spell : erase ts = expression ns e ++ .sym 93 :: ys)
    (clo : 1048576 ≤ s.regs R.cursor)
    (bad : ¬(s.regs R.pc + 4*(e.expand ns.length ns.length 0).code.length < 75536 ∧
      ((e.expand ns.length ns.length 0).ok && checkAddress e) = true))
    (next : ∀ t, Symbols d ns vs t.mem → t.mem (t.regs R.p) = 93 →
      (∃ us, erase us = ys ∧ Tape d t.mem (t.regs R.p + 3) us) → Blocked t → Refused (exprExit m) t) :
    Refused B.expression s := by
  obtain ⟨xs,_,rfl,text,rest⟩ := List.map_eq_append_iff.mp spell
  obtain ⟨_,us,rfl,suffix⟩ := uncons rest
  obtain ⟨input,tail⟩ := Tape.append_iff.mp tape
  by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand ns.length ns.length 0).ok = true
  · have stop : s.mem (s.regs R.p + 3*xs.length) = 93 := tail.1.code
    obtain ⟨t,run,out,_,_⟩ := expr_operand_last e ns.length m env.sym input text env.p env.pc good.1
      env.tmp mode range ⟨by omega,by omega⟩ good.2
    have cap : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound good.1 good.2
    have keep (i : Nat) (hi : 75672 ≤ i) : t.mem i = s.mem i :=
      out.same i (.inr (by omega)) (.inr (by omega))
    have p := env.p
    have sym := env.sym.frame (n := t.mem) fun i hi _ => keep i (by omega)
    have live : Tape d t.mem (t.regs R.start) xs := by
      rw [out.start]; exact input.frame fun i hi _ => keep i (by omega)
    have pos : t.regs R.p = t.regs R.start + 3*xs.length := by rw [out.p,out.start]
    refine before run keep (next t sym ?_ ⟨us,suffix,?_⟩ ?_)
    · rw [out.p,keep _ (by omega),stop]
    · rw [out.p]; exact tail.2.frame fun i hi _ => keep i (by omega)
    · by_cases valid : checkAddress e = true
      · refine .inr ⟨guard e sym live text pos valid,?_,cap,out.cursor.symm ▸ clo⟩
        rw [out.pc]
        exact Nat.le_of_not_lt fun fit => bad ⟨fit,by rw [Bool.and_eq_true]; exact ⟨good.2,valid⟩⟩
      · exact .inl (guard_bad e live text pos valid)
  · obtain ⟨_,run,out⟩ := expr_refuse e ns.length ns.length env.sym input text env.p env.pc env.tmp good
    exact ⟨_,run,out.split,out.total⟩

/-- The only non-transfer setup with a nonempty code prefix is a
literal broadcast. The declaration bound admits its one scratch register. -/
private theorem broadcast (env : Env d ns vs s) (v : Fin (2^64)) {g : Bool}
    (tape : Tape d s.mem (s.regs R.p) [(.lit v.val,g),lf])
    (name : s.regs R.name = s.mem (s.regs R.p)) (prior : s.regs R.pc < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (over : 75536 ≤ s.regs R.pc + 4) : Refused rhs s := by
  have line : s.mem (s.regs R.p + 3) = 10 := tape.2.1.code
  have enter : Run rhs s B.expression (setReg s R.mode 6) :=
    (literal (name.trans tape.1.code)).trans (Run.no (decide_eq_false (not_not_intro line))
      (Run.assign (Run.jump (l := .expression) Run.refl)))
  have stop : s.mem (s.regs R.p + 3) ≠ 43 ∧ s.mem (s.regs R.p + 3) ≠ 45 := by rw [line]; decide
  have ok : ns.length < 27 := Nat.lt_succ_of_le env.sym.table.2.1
  obtain ⟨t,run,out,_,_⟩ := expr_operand_last (s := setReg s R.mode 6) (ts := [(.lit v.val,g)])
    (.lit v) ns.length 6 env.sym ⟨tape.1,trivial⟩ rfl env.p env.pc prior env.tmp rfl (by decide)
    stop (decide_eq_true ok)
  have pc : t.regs R.pc = s.regs R.pc + 4 := out.pc
  have full : Full t := ⟨by omega,by omega,out.cursor.symm ▸ clo⟩
  have finish : Run B.broadcast t B.reserve (setReg (setReg (setReg t R.op 19) R.item 0) R.link 1) :=
    Run.assign (Run.assign (Run.label (single _)))
  refine before (enter.trans run) (fun i hi => out.same i (.inr (by omega)) (.inr (by omega))) ?_
  exact before finish (fun _ _ => rfl) (first_slot full (show 0 < 1 ∧ 1 ≤ 8 by decide))

private theorem assignment (env : Env d ns vs s) (dst : Fin vs.length) (r : Rhs ns.length vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (spell : erase ts = rhsTokens ns vs r)
    (name : s.regs R.name = s.mem (s.regs R.p)) (prior : s.regs R.pc < 75536)
    (clo : 1048576 ≤ s.regs R.cursor)
    (bad : ¬(s.regs R.pc + 4*(Action.assign dst r).setup.code.length < 75536 ∧
      (Action.assign dst r).ok = true)) : Refused rhs s := by
  cases r with
  | load e =>
    obtain ⟨_,_,rfl,text⟩ := uncons spell
    let q := setReg (setReg s R.p (s.regs R.p + 3)) R.mode 5
    have path : Run rhs s B.expression q :=
      Run.yes (l := .vector_address) (decide_eq_true (name.trans tape.1.code))
        (Run.assign (Run.assign (Run.jump (l := .expression) Run.refl)))
    have here : Env d ns vs q := ⟨env.sym,Nat.le_trans env.p (Nat.le_add_right _ _),env.pc,env.tmp⟩
    exact before path (fun _ _ => rfl) (address here e 5 rfl (by decide) []
      (Tape.append_iff.mp tape.2).1 text clo bad fun _ _ close _ => load_exit close)
  | lit v =>
    obtain ⟨_,rfl⟩ := singleton spell
    have ok : ns.length < 27 := Nat.lt_succ_of_le env.sym.table.2.1
    apply broadcast env v tape name prior clo
    refine Nat.le_of_not_lt fun fit => bad ⟨fit,?_⟩
    change (decide (ns.length < 27) && true) = true
    rw [decide_eq_true ok]; rfl
  | mov | complement | bin | reg => exact False.elim (bad ⟨prior,rfl⟩)

private theorem setup (env : Env d ns vs s) (a : Action ns.length vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (prior : s.regs R.pc < 75536) (clo : 1048576 ≤ s.regs R.cursor)
    (name : s.regs R.name = s.mem (s.regs R.p))
    (bad : ¬(s.regs R.pc + 4*a.setup.code.length < 75536 ∧ a.ok = true)) :
    Refused (vectorStart a) s := by
  change Spells ns vs ts a at form
  have spell := form.1
  cases a with
  | store e src =>
    simp only [NamedVector.tokens,NamedVector.address,expression,List.cons_append,List.append_assoc]
      at spell
    obtain ⟨_,_,rfl,text⟩ := uncons spell
    have here : Env d ns vs (ScalarExec.addrStart s) :=
      ⟨env.sym,Nat.le_trans env.p (Nat.le_add_right _ _),env.pc,env.tmp⟩
    refine before (ScalarExec.store_start s) (fun _ _ => rfl) (address here e 1 rfl (by decide)
      [.sym 61,.name (vs.get src)] (Tape.append_iff.mp tape.2).1 text clo bad ?_)
    rintro t sym close ⟨_,suffix,tail⟩ blocked
    obtain ⟨_,_,rfl,last⟩ := uncons suffix
    obtain ⟨_,rfl⟩ := singleton last
    exact store_exit sym src close tail.1.code tail.2.1.code blocked
  | assign dst r =>
    obtain ⟨_,_,rfl,tail⟩ := uncons spell
    obtain ⟨_,_,rfl,text⟩ := uncons tail
    have field : s.mem (s.regs R.name + 3) - 33 = dst.val := by
      rw [name,tape.1.name.1,env.sym.vector,Nat.add_sub_cancel_left]
    have eq : s.mem (s.regs R.p + 3) = 61 := tape.2.1.code
    have path : Run B.vector_assignment s rhs (onRhs s dst.val) := by
      rw [← field]
      exact Run.assign (Run.no (decide_eq_false (not_not_intro eq)) (Run.assign (Run.assign Run.refl)))
    exact before path (fun _ _ => rfl)
      (assignment (env.rhs dst.val) dst r tape.2.2 text rfl prior clo bad)

end VectorRefusal

open VectorRefusal in
/-- Complement of `vector_run_live` at the dispatch cut. `prior` is the
successful PC guard of `next_line` before this statement was dispatched. -/
theorem vector_refuse (a : Action ns.length vs.length) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (p : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (prior : s.regs R.pc < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000)
    (tmp : s.regs R.tmp = ns.length) (name : s.regs R.name = s.mem (s.regs R.p))
    (bad : ¬(s.regs R.pc + 4*(Stmt.vector a).width < 75536 ∧ a.ok = true)) :
    ∃ t, Run (vectorStart a) s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  have env : Env d ns vs s := ⟨sym,p,pc,tmp⟩
  by_cases good : s.regs R.pc + 4*a.setup.code.length < 75536 ∧ a.ok = true
  · exact after_setup env a tape form clo chi name good.1 good.2
      (Nat.le_of_not_lt fun fit => bad ⟨fit,good.2⟩)
  · exact setup env a tape form prior clo name good

end FormLang.Stage2.RegisterGuest
