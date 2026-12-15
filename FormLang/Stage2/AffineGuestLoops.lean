import FormLang.Stage2.AffineCheck
import FormLang.Stage2.AffineGuestCode
import FormLang.Stage2.AffineGuestMachine

/-! Invariants for the three inner loops of the checked-in affine guest.
The input block and the two banks are independent of the initial contents of
all other memory. In particular, the first point writes two sentinel slots
outside the banks, and a destination can alias either (or both) operands. -/
namespace FormLang.Stage2.AffineGuest
open Isa SelfHost SelfHost.Stage1 AffineCheck

/-- Sequence two proofs without changing the source's nesting of `S` nodes. -/
theorem Exec.join {p q s t u} (a : Exec p s t) (b : Exec q t u) : Exec (before p q) s u := by
  induction a with
  | seq left _ _ ih => exact .seq left (ih b)
  | basic h => exact .seq (.basic h) b
  | zero h e _ => exact .seq (.zero h e) b
  | nonzero h e _ => exact .seq (.nonzero h e) b
  | stop h => exact .seq (.stop h) b
  | more h e w _ _ => exact .seq (.more h e w) b

private theorem small {a b : Nat} (h : a + b < 2^64) : plus a b = a + b := Nat.mod_eq_of_lt h

private theorem plus_word (a b : Word) : plus a.toNat b.toNat = (a + b).toNat :=
  (BitVec.toNat_add a b).symm

private theorem bank_addr (r : Reg) : plus r.val 100 = r.val + 100 := small (by omega)
private theorem init_addr (r : Reg) : plus r.val 200 = r.val + 200 := small (by omega)

/-- The only initialization needed at entry to the outer loop. -/
def Control (f : Frame) (k v : Nat) (s : MSt) : Prop :=
  s.regs 1 = 1 ∧ s.regs 2 = 0 ∧ s.regs 3 = k ∧ s.regs 4 = v ∧ At s.mem 524288 f.words

private def BankAt (m : Nat → Nat) (a : Nat) (x : Bank) : Prop :=
  ∀ i : Reg, m (i.val + a) = (x i).toNat

private def Cleared (m : Nat → Nat) (n : Nat) : Prop := ∀ i : Reg,
  n ≤ i.val → m (i.val + 100) = 0 ∧ m (i.val + 200) = 0

private theorem clear_one {f k v n s} (h : Control f k v s) (r5 : s.regs 5 = n+1)
    (hn : n < 27) (zero : Cleared s.mem (n+1)) :
    ∃ t, Exec clearBody s t ∧ Control f k v t ∧ t.regs 5 = n ∧ Cleared t.mem n := by
  obtain ⟨a,b,c,d,input⟩ := h
  apply wp_exec
  have lo : plus 100 n = 100 + n := small (by omega)
  have hi : plus 200 n = 200 + n := small (by omega)
  simp [clearBody, wp, ready, window, act, execB, subI, li, addI, stI, Control, a,b,c,d,r5,lo,hi]
  refine ⟨by omega, by omega, At_upd_out (At_upd_out input (by omega)) (by omega), ?_⟩
  intro i ge
  by_cases eq : i.val = n
  · simp [eq, Nat.add_comm n]
  · have old := zero i (by omega)
    simp (disch := omega) only [upd_apply, ite_eq_right]
    exact old

private theorem clear {f k v n s} (h : Control f k v s) (r5 : s.regs 5 = n)
    (hn : n ≤ 27) (zero : Cleared s.mem n) :
    ∃ t, Exec (.whilenz 5 clearBody) s t ∧ Control f k v t ∧ Cleared t.mem 0 := by
  induction n generalizing s with
  | zero => exact ⟨s, .stop r5, h, zero⟩
  | succ n ih =>
    obtain ⟨_, body, a, b, c⟩ := clear_one h r5 hn zero
    obtain ⟨_, loop, e⟩ := ih a b (by omega) c
    exact ⟨_, .more (by omega) body loop, e⟩

private theorem seed_banks {f k v s} (h : Control f k v s) (hk : k ≤ 27)
    (zero : Cleared s.mem 0) :
    ∃ t, Exec seed s t ∧ Control f k v t ∧
      BankAt t.mem 100 (point k) ∧ BankAt t.mem 200 (point k) := by
  obtain ⟨a,b,c,d,input⟩ := h
  apply wp_exec
  have lo : plus 100 k = 100 + k := small (by omega)
  have hi : plus 200 k = 200 + k := small (by omega)
  simp [seed, wp, ready, window, act, execB, li, addI, stI, Control, a,b,c,d,lo,hi]
  refine ⟨by omega, by omega, At_upd_out (At_upd_out input (by omega)) (by omega), ?_, ?_⟩
  all_goals
    intro i
    obtain ⟨x,y⟩ := zero i (Nat.zero_le _)
    by_cases eq : i.val = k
    · simp [point, eq, Nat.add_comm k]
    · simp (disch := omega) [point, eq, ite_eq_right, x, y]

private def Working (f : Frame) (k v : Nat) (y : Bank) (s : MSt) : Prop :=
  Control f k v s ∧ s.regs 10 = f.out.val ∧ s.regs 11 = 100 ∧
  BankAt s.mem 100 y ∧ BankAt s.mem 200 (point k)

private def Stream (ws : List Nat) (s : MSt) : Prop :=
  At s.mem (s.regs 7) ws ∧ 524288 ≤ s.regs 7 ∧ s.regs 7 + ws.length ≤ window

private def records (f : Frame) (ops : List Op) : List Nat :=
  assemble (ops.map Op.instr) ++ f.terms.flatMap Term.words

private def OpInv (f : Frame) (k v : Nat) (y : Bank) (ops : List Op) (s : MSt) : Prop :=
  Working f k v y s ∧ s.regs 8 = ops.length ∧ s.regs 9 = f.terms.length ∧
    Stream (records f ops) s

private theorem terms_size (ts : List Term) : (ts.flatMap Term.words).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [Term.words, ih]; all_goals omega

private theorem header_run {f k v s} (bounds : Frame.Bounded f) (h : Control f k v s)
    (bank : BankAt s.mem 100 (point k)) (init : BankAt s.mem 200 (point k)) :
    ∃ t, Exec header s t ∧ OpInv f k v (point k) f.code t := by
  obtain ⟨a,b,c,d,input⟩ := h
  obtain ⟨n,m,r,body⟩ := (show s.mem 524288 = f.code.length ∧
      s.mem 524289 = f.terms.length ∧ s.mem 524290 = f.out.val ∧
      At s.mem 524291 (records f f.code) from by
    simpa only [Frame.words, At_cons, records] using input)
  have span : 524291 + (records f f.code).length ≤ window := by
    obtain ⟨_, hn, _, hm⟩ := bounds
    simp only [records, List.length_append, assemble_length, List.length_map, terms_size, window]
    omega
  apply wp_exec
  simp [header, wp, ready, act, execB, li, ldI, addI, OpInv, Working, Control, Stream,
    a, b, c, d, input, bank, init, plus, n, m, r, body, span, window]

private theorem records_cons (f : Frame) (op : Op) (ops : List Op) :
    records f (op :: ops) = encode op.instr ++ records f ops := by simp [records, assemble]

private theorem op_read {f k v y op ops s tag a b} {d : Reg}
    (h : OpInv f k v y (op :: ops) s) (shape : encode op.instr = [tag,d.val,a,b]) :
    ∃ t, Exec opRead s t ∧ OpInv f k v y ops t ∧ t.regs 12 = tag ∧
      t.regs 13 = d.val + 100 ∧ t.regs 14 = a ∧ t.regs 15 = b := by
  obtain ⟨⟨⟨r1,r2,r3,r4,input⟩,out,base,bank,init⟩,r8,r9,data,lo,hi⟩ := h
  simp only [records_cons, shape, List.cons_append, List.nil_append, At_cons,
    List.length_cons, window] at data hi
  obtain ⟨tag',dst,x,z,tail⟩ := data
  have i0 : plus (s.regs 7) 1 = s.regs 7 + 1 := small (by omega)
  have i1 : plus (s.regs 7 + 1) 1 = s.regs 7 + 2 := small (by omega)
  have i2 : plus (s.regs 7 + 2) 1 = s.regs 7 + 3 := small (by omega)
  have i3 : plus (s.regs 7 + 3) 1 = s.regs 7 + 4 := small (by omega)
  apply wp_exec
  simp [opRead, wp, ready, window, act, execB, subI, ldI, addI, OpInv, Working, Control, Stream,
    r1, r2, r3, r4, input, bank, init, out, base, r8, r9, bank_addr, i0, i1, i2, i3,
    tag', dst, x, z, tail, Nat.add_assoc]
  omega

private theorem update_op {f k v y ops s} (h : OpInv f k v y ops s) (d : Reg) (w : Word) :
    OpInv f k v (fun i => if i = d then w else y i) ops
      { s with mem := upd s.mem (d.val + 100) w.toNat } := by
  obtain ⟨⟨⟨a,b,c,e,input⟩,out,base,bank,init⟩,n,m,data,lo,hi⟩ := h
  refine ⟨⟨⟨a,b,c,e,At_upd_out input (by omega)⟩,out,base,?_,?_⟩,n,m,
    At_upd_out data (by dsimp; omega),lo,hi⟩
  · intro i
    by_cases eq : i = d
    · simp [eq]
    · have ne : i.val ≠ d.val := fun h => eq (Fin.ext h)
      simp [eq, ne, bank i]
  · intro i
    simp (disch := omega) only [upd_apply, ite_eq_right]
    exact init i

private theorem write_li {f k v y ops s} (d : Reg) (w : Word) (h : OpInv f k v y ops s)
    (tag : s.regs 12 = 0) (dst : s.regs 13 = d.val + 100) (value : s.regs 14 = w.toNat) :
    ∃ t, Exec opWrite s t ∧ OpInv f k v (step y (.li d w)) ops t := by
  apply wp_exec
  have dest : d.val + 100 < window := by unfold window; omega
  simpa [opWrite, wp, stI, ready, act, execB, tag, dst, value, dest, step_li] using update_op h d w

private theorem write_add {f k v y ops s} (d a b : Reg) (h : OpInv f k v y ops s)
    (tag : s.regs 12 = 1) (dst : s.regs 13 = d.val + 100)
    (left : s.regs 14 = a.val) (right : s.regs 15 = b.val) :
    ∃ t, Exec opWrite s t ∧ OpInv f k v (step y (.add d a b)) ops t := by
  have base := h.1.2.2.1
  have bank := h.1.2.2.2.1
  have fits (i : Reg) : i.val + 100 < window := by unfold window; omega
  apply wp_exec
  simpa [opWrite, wp, stI, ldI, addI, ready, act, execB, tag, dst, left, right, base,
    bank_addr, bank a, bank b, fits, plus_word, step_add, OpInv, Working, Control, Stream]
    using update_op h d (y a + y b)

private theorem op_step {f k v y op ops s} (h : OpInv f k v y (op :: ops) s) :
    ∃ t, Exec opBody s t ∧ OpInv f k v (step y op) ops t := by
  cases op with
  | li d w =>
    obtain ⟨_, rd, inv, tag, dst, value, _⟩ := op_read h
      (show encode (Op.li d w).instr = [0,d.val,w.toNat,0] from rfl)
    obtain ⟨_, wr, out⟩ := write_li d w inv tag dst value
    exact ⟨_, rd.join wr, out⟩
  | add d a b =>
    obtain ⟨_, rd, inv, tag, dst, left, right⟩ := op_read h
      (show encode (Op.add d a b).instr = [1,d.val,a.val,b.val] from rfl)
    obtain ⟨_, wr, out⟩ := write_add d a b inv tag dst left right
    exact ⟨_, rd.join wr, out⟩

private theorem op_loop {f k v y ops s} (h : OpInv f k v y ops s) :
    ∃ t, Exec (.whilenz 8 opBody) s t ∧ OpInv f k v (run ops y) [] t := by
  induction ops generalizing y s with
  | nil => rw [run_nil]; exact ⟨_, .stop h.2.1, h⟩
  | cons op ops ih =>
    obtain ⟨_, body, inv⟩ := op_step h
    obtain ⟨_, loop, done⟩ := ih inv
    rw [run_cons]
    exact ⟨_, .more (by simp [h.2.1]) body loop, done⟩

private def SumInv (f : Frame) (k v : Nat) (y : Bank) (ts : List Term) (acc : Word)
    (s : MSt) : Prop :=
  Working f k v y s ∧ s.regs 9 = ts.length ∧ s.regs 16 = acc.toNat ∧
    s.regs 17 = 200 ∧ Stream (ts.flatMap Term.words) s

private theorem start_sum {f k v y s} (h : OpInv f k v y [] s) :
    ∃ t, Exec (li 16 0 ⨾ li 17 200) s t ∧ SumInv f k v y f.terms 0 t := by
  apply wp_exec
  simpa [wp, li, ready, act, execB, SumInv, Working, Control, Stream, records, assemble]
    using And.intro h.1 h.2.2

private theorem sum_step {f k v y term ts acc s} (h : SumInv f k v y (term :: ts) acc s) :
    ∃ t, Exec termBody s t ∧ SumInv f k v y ts (acc + term.eval (point k)) t := by
  obtain ⟨⟨⟨r1,r2,r3,r4,input⟩,out,base,bank,init⟩,r9,r16,r17,data,lo,hi⟩ := h
  have size : term.words.length = 2 := by cases term <;> rfl
  simp only [List.flatMap_cons, List.length_append, size, window, List.length_flatMap] at hi
  have i0 : plus (s.regs 7) 1 = s.regs 7 + 1 := small (by omega)
  have i1 : plus (s.regs 7 + 1) 1 = s.regs 7 + 2 := small (by omega)
  apply wp_exec
  have read (r : Reg) := init r
  cases term
  all_goals
    simp only [List.flatMap_cons, Term.words, List.cons_append, List.nil_append, At_cons] at data
    obtain ⟨tag,x,tail⟩ := data
    simp [termBody, wp, ready, window, act, execB, subI, ldI, addI, SumInv, Working, Control, Stream,
      r1, r2, r3, r4, input, bank, init, out, base, r9, r16, r17, i0, i1, tag, x, tail,
      Term.eval, plus_word, init_addr, read, Nat.add_assoc]
    omega

private theorem sum_loop {f k v y ts acc s} (h : SumInv f k v y ts acc s) :
    ∃ t, Exec (.whilenz 9 termBody) s t ∧ Working f k v y t ∧
      t.regs 16 = (ts.foldl (fun x term => x + term.eval (point k)) acc).toNat := by
  induction ts generalizing acc s with
  | nil => exact ⟨_, .stop h.2.1, h.1, h.2.2.1⟩
  | cons term ts ih =>
    obtain ⟨_, body, inv⟩ := sum_step h
    obtain ⟨_, loop, done⟩ := ih inv
    exact ⟨_, .more (by simp [h.2.1]) body loop, done⟩

private theorem compare_run {f k v y s} (h : Working f k v y s) (w : Word)
    (sum : s.regs 16 = w.toNat) :
    ∃ t, Exec compareOut s t ∧ Control f k (if y f.out = w then v else 0) t := by
  obtain ⟨⟨r1,r2,r3,r4,input⟩,out,base,bank,_⟩ := h
  have fits : f.out.val + 100 < window := by unfold window; omega
  apply wp_exec
  simp [compareOut, wp, ready, act, execB, subI, li, ldI, addI, Control, r1, r2, r3, r4,
    input, out, base, bank_addr, bank f.out, sum, fits, BitVec.toNat_eq]
  repeat' split
  all_goals omega

/-- One entire outer iteration. The old verdict `v` survives a match and
is replaced by zero on a mismatch. No bank, cursor, or counter assumptions
are needed beyond the four control registers and the input itself. -/
theorem run_point {f k v s} (bounds : Frame.Bounded f) (hk : k < 28)
    (h : Control f (k+1) v s) :
    ∃ t, Exec pointBody s t ∧ Control f k
      (if run f.code (point k) f.out = rhs f.terms (point k) then v else 0) t := by
  have beginPoint : ∃ t, Exec (subI 3 3 1 ⨾ li 5 27) s t ∧ Control f k v t ∧ t.regs 5 = 27 := by
    obtain ⟨a,b,c,d,input⟩ := h
    apply wp_exec
    simp [wp, ready, act, execB, subI, li, Control, a, b, c, d, input]
  obtain ⟨_, dec, ctl, n⟩ := beginPoint
  obtain ⟨_, clearRun, ctl, zero⟩ := clear ctl n (by decide) (by intro i ge; omega)
  obtain ⟨_, seedRun, ctl, bank, init⟩ := seed_banks ctl (Nat.le_of_lt_succ hk) zero
  obtain ⟨_, head, ops⟩ := header_run bounds ctl bank init
  obtain ⟨_, code, rest⟩ := op_loop ops
  obtain ⟨_, start, terms⟩ := start_sum rest
  obtain ⟨_, sum, work, value⟩ := sum_loop terms
  obtain ⟨_, cmp, done⟩ := compare_run work (rhs f.terms (point k)) value
  exact ⟨_, dec.join (.seq clearRun (seedRun.join (head.join
    (.seq code (start.join (.seq sum cmp)))))), done⟩

end FormLang.Stage2.AffineGuest
