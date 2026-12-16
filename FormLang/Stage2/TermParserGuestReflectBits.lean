import FormLang.Stage2.TermParserGuestReflectMemory

/-!
# Word shifts and the 64-cell reverse bit stack

`Stack` lists the bits in pop order. The guest reads high bits, ignores
leading zeros, and pushes the remaining variables at increasing addresses.
The shift in `Run.assign` wraps, including on the last iteration. No
non-overflow assumption is imposed on the raw field or its shifts.
-/
namespace FormLang.Stage2.TermParserGuest.Reflection
open SelfHost SelfHost.Stage1

variable {s r t u a : St} {xs : List Nat} {bs : List Bool}

private structure Stack (s : St) (bs : List Bool) : Prop where
  top : s.regs R.start = 5000 + bs.length
  data : At s.mem 5000 (bs.reverse.map digit)
  size : bs.length ≤ 64

private def record (s : St) (b : Bool) :=
  setReg (store s (s.regs R.start) (digit b)) R.start (s.regs R.start + 1)

private theorem record_ok (h : Inv a xs s) (stk : Stack s bs) (room : bs.length < 64) (b : Bool) :
    Inv a xs (record s b) ∧ Stack (record s b) (b :: bs) := by
  have top := stk.top
  have st := h.scratch (p := s.regs R.start) (digit b) (by omega) (by omega)
  refine ⟨st.same (by constructor <;> rfl) rfl rfl,?_,?_,?_⟩
  · change s.regs R.start + 1 = _
    rw [List.length_cons,top,Nat.add_assoc]
  · change At (Isa.upd s.mem (s.regs R.start) (digit b)) _ _
    have next := At_snoc stk.data (digit b)
    rw [List.length_map,List.length_reverse,← top] at next
    rw [List.reverse_cons,List.map_append]
    exact next
  · rw [List.length_cons]; exact room

private theorem bit_step (h : Inv a xs s) (stk : Stack s bs) (room : bs.length < 64) :
    ∃ r, Run B.bit s B.shift r ∧ Inv a xs r ∧
      Stack r (push bs (decide (s.regs R.val ≥ 2^63))) ∧
      r.regs R.val = s.regs R.val ∧ r.regs R.key = s.regs R.key ∧
      r.regs R.pc = s.regs R.pc ∧ r.regs R.slot = s.regs R.slot ∧ r.regs R.n = s.regs R.n := by
  by_cases high : s.regs R.val ≥ 2^63
  · obtain ⟨inv,stk'⟩ := record_ok h stk room true
    rw [decide_eq_true high]
    exact ⟨_,.yes (decide_eq_true high) (.store (.label (.assign (.label .refl)))),
      inv,stk',rfl,rfl,rfl,rfl,rfl⟩
  rw [decide_eq_false high]
  cases bs with
  | nil =>
    have empty : s.regs R.start = 5000 := stk.top
    exact ⟨s,.no (decide_eq_false high) (.yes (decide_eq_true empty) .refl),
      h,stk,rfl,rfl,rfl,rfl,rfl⟩
  | cons b bs =>
    have nz : s.regs R.start ≠ 5000 := by rw [stk.top,List.length_cons]; omega
    obtain ⟨inv,stk'⟩ := record_ok h stk room false
    exact ⟨_,.no (decide_eq_false high) (.no (decide_eq_false nz)
      (.store (.jump (.assign (.label .refl))))),inv,stk',rfl,rfl,rfl,rfl,rfl⟩

private def shifted (s : St) :=
  let v := s.regs R.val
  setReg (setReg s R.val ((v+v) % 2^64)) R.key (s.regs R.key - 1)

private def bits_check : Cursor :=
  .branch ⟨.reg R.n,.gt,.reg R.budget⟩ Label.invalid.bytes :: .label Label.emit_bit.bytes :: B.emit_bit

private structure Scanned (s t : St) (bs : List Bool) : Prop where
  stack : Stack t bs
  ch : t.regs R.ch = bs.length
  pc : t.regs R.pc = s.regs R.pc
  slot : t.regs R.slot = s.regs R.slot
  n : t.regs R.n = s.regs R.n + 2*bs.length

private theorem push_length (b : Bool) (bs : List Bool) : (push bs b).length ≤ bs.length+1 := by
  unfold push
  split <;> simp

set_option maxRecDepth 1024 in
private theorem charge_bits (h : Inv a xs r) (stk : Stack r bs) :
    ∃ t, Run (B.shift.drop 3) r bits_check t ∧ Inv a xs t ∧ Scanned r t bs := by
  let ch := r.regs R.start - 5000
  let t := setReg (setReg r R.ch ch) R.n (r.regs R.n + ch + ch)
  have path : Run (B.shift.drop 3) r bits_check t := .assign (.assign .refl)
  have len : ch = bs.length := by unfold ch; rw [stk.top,Nat.add_sub_cancel_left]
  refine ⟨t,path,h.same (by constructor <;> rfl) rfl rfl,
    ⟨stk.top,stk.data,stk.size⟩,len,rfl,rfl,?_⟩
  change r.regs R.n + ch + ch = _
  rw [len,Nat.add_assoc,Nat.two_mul]

private theorem scan_loop (h : Inv a xs s) (stk : Stack s bs) (k : Nat)
    (key : s.regs R.key = k+1) (room : bs.length + (k+1) ≤ 64) :
    ∃ t, Run B.bit s bits_check t ∧ Inv a xs t ∧ Scanned s t (scan (k+1) (s.regs R.val) bs) := by
  induction k generalizing s bs
  all_goals
    obtain ⟨r,one,inv,stk',v,ky,pc,slot,n⟩ := bit_step h stk (by omega)
    let z := shifted r
    let more := push bs (decide (s.regs R.val ≥ 2^63))
    have inv' : Inv a xs z := inv.same (by constructor <;> rfl) rfl rfl
    have live : Stack z more := ⟨stk'.top,stk'.data,stk'.size⟩
    rw [scan]
  case zero =>
    have done : ¬r.regs R.key - 1 ≠ 0 := by omega
    have first : Run B.shift r (B.shift.drop 3) z := .assign (.assign (.no (decide_eq_false done) .refl))
    obtain ⟨t,path,post,scan'⟩ := charge_bits inv' live
    exact ⟨t,one.trans (first.trans path),post,scan'.stack,scan'.ch,scan'.pc.trans pc,
      scan'.slot.trans slot,scan'.n.trans (congrArg (· + _) n)⟩
  case succ k ih =>
    have next : r.regs R.key - 1 ≠ 0 := by omega
    have path : Run B.shift r B.bit z := .assign (.assign (.yes (decide_eq_true next) .refl))
    have key' : z.regs R.key = k+1 := by change r.regs R.key - 1 = k+1; omega
    have len : more.length ≤ bs.length + 1 := push_length _ _
    obtain ⟨t,tail,post,scan'⟩ := ih inv' live key' (by omega)
    have val : z.regs R.val = (s.regs R.val + s.regs R.val) % 2^64 := by
      change (r.regs R.val + r.regs R.val) % 2^64 = _
      rw [v]
    rw [val] at scan'
    exact ⟨t,one.trans (path.trans tail),post,scan'.stack,scan'.ch,scan'.pc.trans pc,
      scan'.slot.trans slot,scan'.n.trans (congrArg (· + _) n)⟩

private theorem pop_step (h : Inv a xs s) {b : Bool} (stk : Stack s (b :: bs)) :
    ∃ t, Run B.emit_bit s B.emit_bit t ∧ Inv a (xs ++ [1,digit b]) t ∧ Stack t bs ∧
      t.regs R.ch = s.regs R.ch ∧ t.regs R.pc = s.regs R.pc ∧
      t.regs R.slot = s.regs R.slot ∧ t.regs R.n = s.regs R.n := by
  have top := stk.top
  have size := stk.size
  rw [List.length_cons] at top size
  have data := stk.data
  rw [List.reverse_cons,List.map_append,At_append,List.length_map,List.length_reverse] at data
  have last : s.mem (5000 + bs.length) = digit b := (At_cons.mp data.2).1
  have dec : s.regs R.start - 1 = 5000 + bs.length := by omega
  have active : s.regs R.start ≠ 5000 := by omega
  -- The operand load follows the opcode store, not the other way around.
  have load : Isa.upd s.mem (s.regs R.out) 1 (s.regs R.start - 1) = digit b := by
    have := h.low
    have := h.out
    rw [upd_apply,ite_eq_right (by omega),dec,last]
  let r := setReg s R.start (s.regs R.start - 1)
  have inv : Inv a xs r := h.same (by constructor <;> rfl) rfl rfl
  have path : Run B.emit_bit s B.emit_bit (put r [1,digit b]) := by
    rw [← load]
    exact .no (decide_eq_false active) (.assign (.store (.store (.assign (.jump .refl)))))
  refine ⟨_,path,inv.append _,⟨dec,?_,by omega⟩,rfl,rfl,rfl,rfl⟩
  apply At_frame data.1
  intro k _ hi
  rw [List.length_map,List.length_reverse] at hi
  exact inv.below _ k (by omega)

private theorem pop_loop (h : Inv a xs s) (stk : Stack s bs) :
    ∃ t, Run B.emit_bit s B.emit_zero t ∧ Inv a (xs ++ variables bs) t ∧
      t.regs R.ch = s.regs R.ch ∧ t.regs R.pc = s.regs R.pc ∧
      t.regs R.slot = s.regs R.slot ∧ t.regs R.n = s.regs R.n := by
  induction bs generalizing s xs with
  | nil =>
    have empty : s.regs R.start = 5000 := stk.top
    rw [show variables [] = [] by rfl,List.append_nil]
    exact ⟨s,.yes (decide_eq_true empty) .refl,h,rfl,rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨r,one,inv,stk',ch,pc,slot,n⟩ := pop_step h stk
    obtain ⟨t,rest,post,ch',pc',slot',n'⟩ := ih inv stk'
    rw [List.append_assoc] at post
    exact ⟨t,one.trans rest,post,ch'.trans ch,pc'.trans pc,slot'.trans slot,n'.trans n⟩

private theorem nonzero (h : Inv a xs s) (ok : Success B.bit s u)
    (key : s.regs R.key = 64) (start : s.regs R.start = 5000) :
    ∃ t, Success B.emit_zero t u ∧ Inv a (xs ++ variables (TermQuote.scanWord (s.regs R.val))) t ∧
      t.regs R.ch = (TermQuote.scanWord (s.regs R.val)).length ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.slot = s.regs R.slot ∧
      t.regs R.n = s.regs R.n + 2*(TermQuote.scanWord (s.regs R.val)).length ∧
      t.regs R.n ≤ a.regs R.budget := by
  have stack : Stack s [] := ⟨start,At_nil _ _,by decide⟩
  obtain ⟨r,run,inv,scanned⟩ := scan_loop h stack 63 key (by decide)
  change Scanned s r (scan 64 (s.regs R.val) []) at scanned
  rw [scan_eq] at scanned
  obtain ⟨bound,next⟩ := inv.check (ok.after run)
  obtain ⟨t,emit,post,ch,pc,slot,n⟩ := pop_loop inv scanned.stack
  exact ⟨t,next.after (.label emit),post,ch.trans scanned.ch,pc.trans scanned.pc,
    slot.trans scanned.slot,n.trans scanned.n,n.symm ▸ bound⟩

/-- Load one field, with `pc` advanced exactly once even on the zero
shortcut. The nonzero case includes the bit reservation and all stack pops. -/
theorem bit_variables (h : Inv a xs s) (ok : Success B.image_field s u) {w : Nat}
    (read : s.mem (s.regs R.base + s.regs R.pc) = w) (bound : s.regs R.n ≤ a.regs R.budget) :
    ∃ t, Success B.emit_zero t u ∧ Inv a (xs ++ variables (digits w)) t ∧
      t.regs R.ch = (digits w).length ∧ t.regs R.pc = s.regs R.pc + 1 ∧
      t.regs R.slot = s.regs R.slot ∧ t.regs R.n = s.regs R.n + 2*(digits w).length ∧
      t.regs R.n ≤ a.regs R.budget := by
  let v := s.mem (s.regs R.base + s.regs R.pc)
  let r := setReg (setReg (setReg s R.val v) R.pc (s.regs R.pc+1)) R.ch 0
  by_cases zero : w = 0
  · have hit : v = 0 := read.trans zero
    have path : Run B.image_field s B.emit_zero r :=
      .assign (.assign (.assign (.yes (decide_eq_true hit) .refl)))
    rw [digits,ite_eq_left zero,show variables [] = [] by rfl,List.append_nil]
    exact ⟨_,ok.after path,h.same (by constructor <;> rfl) rfl rfl,rfl,rfl,rfl,rfl,bound⟩
  have miss : v ≠ 0 := fun eq => zero (read.symm.trans eq)
  let t := setReg (setReg r R.key 64) R.start 5000
  have path : Run B.image_field s B.bit t := .assign (.assign (.assign
    (.no (decide_eq_false miss) (.assign (.assign (.label .refl))))))
  have inv : Inv a xs t := h.same (by constructor <;> rfl) rfl rfl
  have result := nonzero inv (ok.after path) rfl rfl
  have eq : t.regs R.val = w := read
  rw [eq] at result
  rw [digits,ite_eq_right zero]
  exact result

end FormLang.Stage2.TermParserGuest.Reflection
