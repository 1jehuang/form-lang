import FormLang.Stage2.HostedDriverRun
import FormLang.Stage1.Run

/-! A single iteration of the slot 22 table loop. The three decimal
steps use the actual repeated additions of `driver.form`, not an assumed
parse. The only writes are the pointer, the length and the LF replacement. -/
namespace FormLang.Stage2.HostedDriver.Table
open SelfHost SelfHost.Stage1

structure Row where
  a : Nat
  b : Nat
  c : Nat
  value : List Nat

def Row.id (r : Row) := 100 * (r.a - 48) + 10 * (r.b - 48) + (r.c - 48)

def Row.raw (r : Row) := r.a :: r.b :: r.c :: 32 :: (r.value ++ [10])

theorem Row.size (r : Row) : r.raw.length = r.value.length + 5 := by
  simp only [raw, List.length_cons, List.length_append, List.length_nil]

def Digit (c : Nat) := 48 ≤ c ∧ c ≤ 57

structure Row.Valid (r : Row) : Prop where
  first : Digit r.a
  second : Digit r.b
  third : Digit r.c
  nonempty : r.value ≠ []
  clean : ∀ x ∈ r.value, x ≠ 0 ∧ x ≠ 10

theorem Row.Valid.bound {r : Row} (h : r.Valid) : r.id < 1000 := by
  obtain ⟨_,ha⟩ := h.first
  obtain ⟨_,hb⟩ := h.second
  obtain ⟨_,hc⟩ := h.third
  unfold Row.id
  omega

private def push (v c : Nat) := 10 * v + (c - 48)

private def testDigit : Code := B.number.drop 6
private def space : Code := B.number.drop 7

private theorem put {s t : St} {p q : Code} {e : NamedScalar.Expr 20 true} {i : Fin 20}
    {v : Nat} (value : e.eval s = v) (ok : HostPort.SafeExpr e s)
    (rest : Run p (setReg s i v) q t []) : Run (.scalar (.assign i e) :: p) s q t [] := by
  subst v
  exact Run.assign ok rest

private theorem digit {s : St} {p q v c : Nat} (hp : s.regs R.p = p) (hq : s.regs R.q = q)
    (hv : s.regs R.id = v) (byte : s.mem p = c) (ok : Digit c) (small : v < 100)
    (room : p < 332768) : ∃ t, Run B.number s testDigit t [] ∧ t.mem = s.mem ∧
      t.regs R.p = p+1 ∧ t.regs R.q = q ∧ t.regs R.id = push v c := by
  obtain ⟨lo,hi⟩ := ok
  let n := v + v
  let a := setReg (setReg s R.ch c) R.n n
  have load : s.mem (s.regs R.p) = c := hp ▸ byte
  have dbl : s.regs R.id + s.regs R.id = n := by rw [hv]
  have nextId : n+n+n+n+n+c - 48 = push v c := by unfold push n; omega
  refine ⟨setReg (setReg a R.id (push v c)) R.p (p+1), ?_, rfl, rfl, hq, rfl⟩
  refine put load ⟨trivial,show s.regs R.p < 33554432 by omega⟩ ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr lo)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr hi)) trivial trivial ?_
  refine put dbl ⟨trivial,trivial,show s.regs R.id + s.regs R.id < 2^64 by omega⟩ ?_
  have fits : n+n+n+n+n+c < 2^64 := by unfold n; omega
  refine put nextId ⟨⟨⟨⟨⟨⟨trivial,trivial,show n+n < 2^64 by omega⟩,
    trivial,show n+n+n < 2^64 by omega⟩,trivial,show n+n+n+n < 2^64 by omega⟩,
    trivial,show n+n+n+n+n < 2^64 by omega⟩,trivial,fits⟩,trivial⟩ ?_
  exact put (congrArg (· + 1) hp) ⟨trivial,trivial,show s.regs R.p + 1 < 2^64 by omega⟩ Run.refl

private theorem again {s : St} (h : s.regs R.p < s.regs R.q) :
    Run testDigit s B.number s [] := Run.yes (l := .number) (decide_eq_true h) trivial trivial Run.refl

private theorem number {s : St} {p : Nat} {r : Row} (hp : s.regs R.p = p)
    (input : At s.mem p r.raw) (valid : r.Valid) (room : p ≤ 332763) :
    ∃ t, Run B.line s space t [] ∧ t.mem = s.mem ∧ t.regs R.p = p+3 ∧ t.regs R.id = r.id := by
  have data := input
  simp only [Row.raw,At_cons] at data
  obtain ⟨ha,hb,hc,_⟩ := data
  have a := valid.first
  have b := valid.second
  unfold Digit at a b
  have nz : s.mem (s.regs R.p) ≠ 0 := by rw [hp,ha]; omega
  have limit : ¬ s.regs R.p > 332763 := by omega
  let u := setReg (setReg s R.id 0) R.q (p+3)
  have start : Run B.line s B.number u [] := by
    refine Run.no (decide_eq_false nz) ⟨trivial,show s.regs R.p < 33554432 by omega⟩ trivial ?_
    refine Run.no (decide_eq_false limit) trivial trivial (Run.assign trivial ?_)
    exact put (congrArg (· + 3) hp) ⟨trivial,trivial,show s.regs R.p + 3 < 2^64 by omega⟩
      (Run.label Run.refl)
  obtain ⟨x,one,mx,px,qx,ix⟩ := digit (s := u) hp (q := p+3) rfl (v := 0) rfl
    ha valid.first (by decide) (by omega)
  obtain ⟨y,two,my,py,qy,iy⟩ := digit px qx ix (c := r.b) (by rw [mx]; exact hb)
    valid.second (by unfold push; omega) (by omega)
  obtain ⟨z,three,mz,pz,qz,iz⟩ := digit py qy iy (c := r.c) (by rw [my,mx]; exact hc)
    valid.third (by unfold push; omega) (by omega)
  have step₁ := one.thenSilent (again (by omega))
  have step₂ := two.thenSilent (again (by omega))
  have done : Run testDigit z space z [] :=
    Run.no (decide_eq_false (show ¬ z.regs R.p < z.regs R.q by omega)) trivial trivial Run.refl
  refine ⟨z, start.thenSilent (step₁.thenSilent (step₂.thenSilent (three.thenSilent done))),
    mz.trans (my.trans mx), pz, ?_⟩
  rw [iz]
  unfold push Row.id
  omega

private theorem write {s t : St} {p q : Code} {a e : NamedScalar.Expr 20 true} {i v : Nat}
    (addr : a.eval s = i) (value : e.eval s = v) (off : i ≠ 9999) (fits : i < 33554432)
    (aok : HostPort.SafeExpr a s) (eok : HostPort.SafeExpr e s)
    (rest : Run p (store s i v) q t []) : Run (.scalar (.store a e) :: p) s q t [] := by
  subst i v
  exact Run.store off aok eok fits rest

private theorem delimiter {s : St} {p k : Nat} (hp : s.regs R.p = p) (hk : s.regs R.id = k)
    (pos : 0 < k) (small : k < 1000) (sep : s.mem p = 32) (empty : s.mem (1000+k) = 0)
    (room : p < 332768) : ∃ t, Run space s B.row t [] ∧ t.mem = Isa.upd s.mem (1000+k) (p+1) ∧
      t.regs R.p = p+1 ∧ t.regs R.id = k := by
  have nz : s.regs R.id ≠ 0 := by omega
  have blank : ¬ s.mem (s.regs R.p) ≠ 32 := by rw [hp,sep]; simp
  have fresh : ¬ s.mem (1000+s.regs R.id) ≠ 0 := by rw [hk,empty]; simp
  have addr : 1000+s.regs R.id < 33554432 := by omega
  have fits : 1000+s.regs R.id < 2^64 := by omega
  refine ⟨store (setReg s R.p (p+1)) (1000+k) (p+1), ?_, rfl, rfl, hk⟩
  refine Run.no (decide_eq_false nz) trivial trivial ?_
  refine Run.no (decide_eq_false blank) ⟨trivial,show s.regs R.p < 33554432 by omega⟩ trivial ?_
  refine Run.no (decide_eq_false fresh) ⟨⟨trivial,trivial,fits⟩,addr⟩ trivial ?_
  refine put (congrArg (· + 1) hp) ⟨trivial,trivial,show s.regs R.p + 1 < 2^64 by omega⟩ ?_
  exact write (congrArg (1000 + ·) hk) (v := p+1) rfl (by omega) (by omega)
    ⟨trivial,trivial,fits⟩ trivial (Run.label Run.refl)

private theorem scan {s : St} {p : Nat} {xs : List Nat} (hp : s.regs R.p = p)
    (input : At s.mem p (xs ++ [10])) (clean : ∀ x ∈ xs, x ≠ 0 ∧ x ≠ 10)
    (room : p + xs.length < 332768) : ∃ t, Run B.row s B.store t [] ∧ t.mem = s.mem ∧
      t.regs R.p = p + xs.length ∧ t.regs R.id = s.regs R.id := by
  induction xs generalizing s p with
  | nil =>
    have lf : s.mem (s.regs R.p) = 10 := by rw [hp]; exact (At_cons.mp input).1
    have nz : s.mem (s.regs R.p) ≠ 0 := by omega
    have addr : s.regs R.p < 33554432 := by omega
    refine ⟨s, ?_, rfl, hp, rfl⟩
    refine Run.no (decide_eq_false (show ¬ s.regs R.p ≥ 332768 by omega)) trivial trivial ?_
    refine Run.no (decide_eq_false nz) ⟨trivial,addr⟩ trivial ?_
    exact Run.yes (l := .store) (decide_eq_true lf) ⟨trivial,addr⟩ trivial Run.refl
  | cons x xs ih =>
    rw [List.length_cons] at room ⊢
    obtain ⟨byte,tail⟩ := At_cons.mp input
    obtain ⟨nz,nlf⟩ := clean x (.head _)
    have read : s.mem (s.regs R.p) = x := by rw [hp,byte]
    have addr : s.regs R.p < 33554432 := by omega
    have step : Run B.row s B.row (setReg s R.p (p+1)) [] := by
      refine Run.no (decide_eq_false (show ¬ s.regs R.p ≥ 332768 by omega)) trivial trivial ?_
      refine Run.no (decide_eq_false (read ▸ nz : s.mem (s.regs R.p) ≠ 0)) ⟨trivial,addr⟩ trivial ?_
      refine Run.no (decide_eq_false (read ▸ nlf : s.mem (s.regs R.p) ≠ 10)) ⟨trivial,addr⟩ trivial ?_
      refine put (congrArg (· + 1) hp) ⟨trivial,trivial,show s.regs R.p + 1 < 2^64 by omega⟩ ?_
      exact Run.jump (l := .row) Run.refl
    obtain ⟨t,path,mem,endPos,id⟩ := ih (s := setReg s R.p (p+1)) (p := p+1) rfl tail
      (fun c h => clean c (.tail _ h)) (by omega)
    exact ⟨t,step.thenSilent path,mem,by omega,id⟩

private theorem close {s : St} {p k n : Nat} (hp : s.regs R.p = p + n) (hk : s.regs R.id = k)
    (ptr : s.mem (1000+k) = p) (small : k < 1000) (lo : 300000 ≤ p) (hi : p + n < 332768) :
    ∃ t, Run B.store s B.line t [] ∧ t.mem = Isa.upd (Isa.upd s.mem (2000+k) n) (p+n) 0 ∧
      t.regs R.p = p+n+1 := by
  have len : s.regs R.p - s.mem (1000+s.regs R.id) = n := by rw [hp,hk,ptr]; omega
  refine ⟨setReg (store (store s (2000+k) n) (p+n) 0) R.p (p+n+1), ?_, rfl, rfl⟩
  refine write (congrArg (2000 + ·) hk) len (by omega) (by omega)
    ⟨trivial,trivial,show 2000 + s.regs R.id < 2^64 by omega⟩
    ⟨trivial,⟨trivial,trivial,show 1000 + s.regs R.id < 2^64 by omega⟩,
      show 1000 + s.regs R.id < 33554432 by omega⟩ ?_
  refine write hp (v := 0) rfl (by omega) (by omega) trivial trivial ?_
  refine put (congrArg (· + 1) hp) ⟨trivial,trivial,show s.regs R.p + 1 < 2^64 by omega⟩ ?_
  exact Run.jump (l := .line) Run.refl

def Row.install (r : Row) (m : Mem) (p : Nat) : Mem :=
  let indexed := Isa.upd m (1000+r.id) (p+4)
  Isa.upd (Isa.upd indexed (2000+r.id) r.value.length) (p+4+r.value.length) 0

theorem Row.run {s : St} {p : Nat} {r : Row} (valid : r.Valid) (pos : 0 < r.id)
    (hp : s.regs R.p = p) (lo : 300000 ≤ p) (hi : p + r.raw.length ≤ 332768)
    (input : At s.mem p r.raw) (empty : s.mem (1000+r.id) = 0) :
    ∃ t, Run B.line s B.line t [] ∧ t.mem = r.install s.mem p ∧ t.regs R.p = p + r.raw.length := by
  have small := valid.bound
  rw [Row.size] at hi
  obtain ⟨x,head,mx,px,ix⟩ := number hp input valid (by omega)
  rw [Row.raw,At_cons,At_cons,At_cons,At_cons] at input
  obtain ⟨_,_,_,sep,body⟩ := input
  obtain ⟨y,beginRow,my,py,iy⟩ := delimiter px ix pos small (by rw [mx]; exact sep)
    (by rw [mx,empty]) (by omega)
  have data : At y.mem (p+4) (r.value ++ [10]) := by
    rw [my,mx]
    exact At_upd_out body (.inl (by omega))
  obtain ⟨z,loop,mz,pz,iz⟩ := scan py data valid.clean (by omega)
  have ptr : z.mem (1000+r.id) = p+4 := by rw [mz,my,upd_apply,ite_eq_left rfl]
  obtain ⟨t,save,mt,pt⟩ := close pz (iz.trans iy) ptr small (by omega) (by omega)
  refine ⟨t, head.thenSilent (beginRow.thenSilent (loop.thenSilent save)), ?_, ?_⟩
  · rw [mt,mz,my,mx]; rfl
  · rw [Row.size]; omega

end FormLang.Stage2.HostedDriver.Table
