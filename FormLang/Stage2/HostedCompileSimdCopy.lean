import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.HostedCompileAssembleInput

/-!
# Slot 23: counted copies around the SIMD call

All four loops are post-tested. The source may be either above or below
its destination. The suffix invariant keeps the actual unread source in
the evolving RAM and accounts for every store, not just the last word.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open SelfHost SelfHost.Stage1 ProofDriver
open Assemble (counter bump)

private def Step (loop tail : Code) (state : RAM → Nat → St) (dst src n : Nat) : Prop :=
  ∀ m i, i < n → Run loop (state m i) (if i+1 < n then loop else tail)
    (state (Isa.upd m (dst+i) (m (src+i))) (i+1)) []

variable {loop tail : Code} {state : RAM → Nat → St} {dst src n i : Nat} {m : RAM} {xs : List Nat}

private theorem suffix (step : Step loop tail state dst src n)
    (apart : dst + n ≤ src ∨ src + n ≤ dst)
    (data : At m (src+i) xs) (len : i + xs.length = n) :
    Run (if i < n then loop else tail) (state m i) tail
      (state (write m (dst+i) xs) (i + xs.length)) [] := by
  induction xs generalizing m i with
  | nil =>
    rw [ite_eq_right (show ¬ i < n by simpa using Nat.not_lt_of_ge (Nat.le_of_eq len.symm))]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := At_cons.mp data
    rw [List.length_cons] at len ⊢
    rw [ite_eq_left (show i < n by omega)]
    have move := step m i (by omega)
    rw [head] at move
    apply Run.silentThen move
    rw [write,Nat.add_assoc dst,show i + (xs.length+1) = i+1 + xs.length by omega]
    apply ih _ (by omega)
    rw [← Nat.add_assoc]
    exact At_upd_out rest (by omega)

private theorem copy (step : Step loop tail state dst src n) (pos : 0 < n)
    (apart : dst + n ≤ src ∨ src + n ≤ dst) (data : At m src xs) (len : xs.length = n) :
    Run loop (state m 0) tail (state (write m dst xs) n) [] := by
  simpa only [len,ite_eq_left pos,Nat.zero_add,Nat.add_zero] using
    suffix step apart (i := 0) data ((Nat.zero_add _).trans len)

private abbrev Expr := NamedScalar.Expr 23 true

private def body (l : Label) (tail : Code) (d b : Expr) (r : Fin 23) : Code :=
  .scalar (.store (.bin d .add (.reg R.p)) (.load (.bin b .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p,.lt,.reg r⟩ l.bytes :: tail

private def Fixed (s : St) (e : Expr) (a : Nat) : Prop :=
  ∀ m i, e.eval (counter s m i) = a ∧ HostPort.SafeExpr e (counter s m i)

private theorem wordStep {l : Label} {d b : Expr} {r : Fin 23} {s : St}
    (shape : l.cursor = body l tail d b r) (toAddr : Fixed s d dst) (fromAddr : Fixed s b src)
    (stop : ∀ m i, (counter s m i).regs r = n) (off : 9999 < dst)
    (wr : dst + n ≤ 33554432) (rd : src + n ≤ 33554432) :
    Step l.cursor tail (counter s) dst src n := by
  intro m i small
  obtain ⟨dval,dsafe⟩ := toAddr m i
  obtain ⟨bval,bsafe⟩ := fromAddr m i
  have out : d.eval (counter s m i) + i ≠ 9999 := by omega
  have da : d.eval (counter s m i) + i < 2^64 := by omega
  have dw : d.eval (counter s m i) + i < 33554432 := by omega
  have ba : b.eval (counter s m i) + i < 2^64 := by omega
  have br : b.eval (counter s m i) + i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  have branch (u : RAM) : Run (.branch ⟨.reg R.p,.lt,.reg r⟩ l.bytes :: tail)
      (counter s u (i+1)) (if i+1 < n then l.cursor else tail) (counter s u (i+1)) [] := by
    split
    · rename_i more
      have ok : i+1 < (counter s u (i+1)).regs r := by rw [stop]; exact more
      exact Run.yes (l := l) (decide_eq_true ok) trivial trivial Run.refl
    · rename_i done
      have ok : ¬ i+1 < (counter s u (i+1)).regs r := by rw [stop]; exact done
      exact Run.no (decide_eq_false ok) trivial trivial Run.refl
  conv => arg 1; rw [shape]
  rw [← dval,← bval]
  have path := branch (Isa.upd m (d.eval (counter s m i)+i) (m (b.eval (counter s m i)+i)))
  rw [← bump] at path ⊢
  exact Run.store out ⟨dsafe,trivial,da⟩ ⟨⟨bsafe,trivial,ba⟩,br⟩ dw
    (Run.assign ⟨trivial,trivial,inc⟩ path)

/-- Rows and payload use the same post-tested forward copy. -/
theorem stageRows (s : St) (base : s.regs R.image = 18874368) (dest : s.regs R.dst = dst)
    (count : s.regs R.w = n) (pos : 0 < n) (off : 9999 < dst) (room : dst+n ≤ 9000000)
    (data : At m 18874368 xs) (len : xs.length = n) :
    Run B.stage_rows (counter s m 0) (B.stage_rows.drop 3) (counter s (write m dst xs) n) [] := by
  exact copy (wordStep (l := .stage_rows) (d := .reg R.dst) (b := .reg R.image) (r := R.w)
    rfl (fun _ _ => ⟨dest,trivial⟩) (fun _ _ => ⟨base,trivial⟩) (fun _ _ => count) off
    (by omega) (by omega)) pos (.inl (by omega)) data len

theorem stagePayload (s : St) (base : s.regs R.start = 22025216) (dest : s.regs R.dst = dst)
    (count : s.regs R.limit = n) (pos : 0 < n) (off : 9999 < dst) (room : dst+n ≤ 9000000)
    (data : At m 22025216 xs) (len : xs.length = n) :
    Run B.stage_payload (counter s m 0) (B.stage_payload.drop 3) (counter s (write m dst xs) n) [] := by
  exact copy (wordStep (l := .stage_payload) (d := .reg R.dst) (b := .reg R.start) (r := R.limit)
    rfl (fun _ _ => ⟨dest,trivial⟩) (fun _ _ => ⟨base,trivial⟩) (fun _ _ => count) off
    (by omega) (by omega)) pos (.inl (by omega)) data len

theorem installPayload (s : St) (dest : s.regs R.start = 22025216) (width : s.regs R.w ≤ 65536)
    (count : s.regs R.limit = n) (pos : 0 < n) (room : n ≤ 241664) (m : RAM) :
    Run B.install_payload (counter s m 0) (B.install_payload.drop 3)
      (counter s (write m 22025216 (read m (9000000 + s.regs R.w) n)) n) [] := by
  have add : 9000000 + s.regs R.w < 2^64 := by omega
  exact copy (wordStep (l := .install_payload) (d := .reg R.start)
    (b := .bin (.lit 9000000) .add (.reg R.w)) (r := R.limit)
    rfl (fun _ _ => ⟨dest,trivial⟩) (fun _ _ => ⟨rfl,trivial,trivial,add⟩) (fun _ _ => count)
    (by decide) (by omega) (by omega)) pos (.inr (by omega)) read_at read_length

/-- `q` indexes entries. `p` measures the corresponding four-word row offset. -/
def tableCounter (s : St) (m : RAM) (i : Nat) := setReg (counter s m (4*i)) R.q i

private theorem tableBump (s : St) (m : RAM) (i a x : Nat) :
    setReg (setReg (store (tableCounter s m i) a x) R.q (i+1)) R.p (4*i+4) =
      tableCounter s (Isa.upd m a x) (i+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.p
  · subst r
    exact (Nat.mul_succ 4 i).symm
  by_cases hq : r = R.q
  · subst r; rfl
  simp only [tableCounter,counter,setReg,store,serve,HostPort.setReg,HostPort.store,HostPort.serve,
    ite_eq_right hp,ite_eq_right hq]

private theorem tableBack (s : St) (m : RAM) (i : Nat) :
    Run (.branch ⟨.reg R.p,.le,.reg R.w⟩ Label.stage_table.bytes :: B.before_393)
      (tableCounter s m i) (if i < s.regs R.w / 4 + 1 then B.stage_table else B.before_393)
      (tableCounter s m i) [] := by
  split
  · exact Run.yes (l := .stage_table) (decide_eq_true (show 4*i ≤ s.regs R.w by omega))
      trivial trivial Run.refl
  · exact Run.no (decide_eq_false (show ¬ 4*i ≤ s.regs R.w by omega)) trivial trivial Run.refl

private theorem tableStep (s : St) (dest : s.regs R.dst = dst) (width : s.regs R.w ≤ 65536)
    (off : 9999 < dst) (room : dst + (s.regs R.w / 4 + 1) ≤ 9000000) :
    Step B.stage_table B.before_393 (tableCounter s) dst (16777216 + 4194304) (s.regs R.w / 4 + 1) := by
  intro m i small
  have out : s.regs R.dst + i ≠ 9999 := by omega
  have da : s.regs R.dst + i < 2^64 := by omega
  have dw : s.regs R.dst + i < 33554432 := by omega
  have ba : (16777216 + 4194304) + i < 2^64 := by omega
  have br : (16777216 + 4194304) + i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  have inc4 : 4*i+4 < 2^64 := by omega
  have path := tableBack s (Isa.upd m (s.regs R.dst+i) (m ((16777216 + 4194304)+i))) (i+1)
  rw [← dest]
  rw [← tableBump] at path ⊢
  have table : 16777216 + 4194304 < 2^64 := by decide
  exact Run.store out ⟨trivial,trivial,da⟩ ⟨⟨⟨trivial,trivial,table⟩,trivial,ba⟩,br⟩ dw
    (Run.assign ⟨trivial,trivial,inc⟩ (Run.assign ⟨trivial,trivial,inc4⟩ path))

/-- The inclusive `p <= w` test copies exactly `w / 4 + 1` entries,
including for a width that is not a multiple of four. -/
theorem stageTable (s : St) (dest : s.regs R.dst = dst) (count : s.regs R.w = n) (width : n ≤ 65536)
    (off : 9999 < dst) (room : dst + (n / 4 + 1) ≤ 9000000)
    (data : At m 20971520 xs) (len : xs.length = n / 4 + 1) :
    Run B.stage_table (tableCounter s m 0) B.before_393
      (tableCounter s (write m dst xs) (n / 4 + 1)) [] := by
  subst n
  exact copy (tableStep s dest width off room) (Nat.succ_pos _) (.inl (by omega)) data len

end FormLang.Stage2.HostedCompile.Simd
