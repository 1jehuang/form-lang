import FormLang.Sys.Kernel

/-!
Bounded round robin over `Kernel.Ring`. Word 60 points to the current record.
r0 = N, r1 = flag displacement D (use 4*N for a shadow table). Record j at
64+4*j has its usual next pointer at +3 and a runtime flag at +D, zero blocked.
Only r16..24 are scratch. r20 reports success, r17 is the resulting current
pointer. A miss does not store. The caller can invoke the same code again.
-/
namespace FormLang.Sys.KReady
open Isa Sys Kernel

def schedule : Sys Exp := do
  let cur ← imm CUR
  let p ← load cur
  let link ← imm 3
  let one ← imm 1
  let found ← var 0
  let left ← add (arg 0) found
  whileNz left do
    let a ← add p link
    emit (.basic (.ld p.reg a.reg))
    let f ← add p (arg 1)
    let ready ← load f
    ifZero ready (setSub left left one) do
      store cur p
      setImm found 1
      setImm left 0
  return found

private def setup : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.basic (.li 16 CUR)) (.basic (.ld 17 16)))
    (.basic (.li 18 3))) (.basic (.li 19 1))) (.basic (.li 20 0))) (.basic (.add 21 0 20))

private def probe : Stmt :=
  .seq (.seq (.seq (.basic (.add 22 17 18)) (.basic (.ld 17 22)))
    (.basic (.add 23 17 1))) (.basic (.ld 24 23))

private def accept : Stmt :=
  .seq (.seq (.basic (.st 16 17)) (.basic (.li 20 1))) (.basic (.li 21 0))

private def scan : Stmt :=
  .whilenz 21 (.seq probe (.ifz 24 (.basic (.sub 21 21 19)) accept))

private theorem code : gen schedule = .seq setup scan := rfl

/-- Candidate after skipping `k` successors. -/
def candidate (N i k : Nat) := (i + k + 1) % N

def flag (m : Nat → Nat) (D j : Nat) := m (rec j + D)

def First (m : Nat → Nat) (D N i k : Nat) : Prop :=
  flag m D (candidate N i k) ≠ 0 ∧ ∀ t, t < k → flag m D (candidate N i t) = 0

private structure Inv (m : Nat → Nat) (D N i d n : Nat) (s : MSt) : Prop where
  mem : s.mem = m
  off : s.regs 1 = D
  cur : s.regs 16 = CUR
  ptr : s.regs 17 = rec ((i + d) % N)
  link : s.regs 18 = 3
  one : s.regs 19 = 1
  found : s.regs 20 = 0
  left : s.regs 21 = n

private theorem recost {a b : Cost Res} {p : Stmt} {s u : MSt}
    (e : Eval p s u a) (eq : a = b) : Eval p s u b := eq ▸ e

private theorem scan_spec {m : Nat → Nat} {D N i : Nat} (hr : Ring N m) (hi : i < N)
    (n d : Nat) (s : MSt) (h : Inv m D N i d n s) (len : d + n = N)
    (past : ∀ t, t < d → flag m D (candidate N i t) = 0) :
    (∃ k u, k < N ∧ First m D N i k ∧
      Eval scan s u (mk (8*(k-d) + 12) (2*(k-d)+2) 1 (3*(k-d)+5)) ∧
      u.regs 20 = 1 ∧ u.regs 17 = rec (candidate N i k) ∧
      u.mem = upd m CUR (rec (candidate N i k))) ∨
    ((∀ t, t < N → flag m D (candidate N i t) = 0) ∧
      ∃ u, Eval scan s u (mk (8*n+1) (2*n) 0 (3*n+1)) ∧
        u.regs 20 = 0 ∧ u.regs 17 = rec i ∧ u.mem = m) := by
  induction n generalizing d s with
  | zero =>
    simp only [Nat.add_zero] at len
    subst d
    exact .inr ⟨past, s, .w_z h.left, h.found,
      by rw [h.ptr, Nat.add_mod_right, Nat.mod_eq_of_lt hi], h.mem⟩
  | succ n ih =>
    let v := srun probe s
    have ep : Eval probe s v (mk 4 2 0 0) := by
      exact recost (straight_eval probe rfl s) (by simp_cost)
    have nx : m (rec ((i+d)%N) + 3) = rec (candidate N i d) := by
      rw [hr _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod]; rfl
    have vp : v.regs 17 = rec (candidate N i d) := by
      simp [v, probe, srun, execB, upd, h.ptr, h.link, h.mem, nx]
    have vf : v.regs 24 = flag m D (candidate N i d) := by
      simp [v, probe, srun, execB, upd, h.ptr, h.link, h.mem, nx, h.off, flag]
    have nz : s.regs 21 ≠ 0 := by rw [h.left]; omega
    by_cases z : flag m D (candidate N i d) = 0
    · let w := execB (.sub 21 21 19) v
      have hw : Inv m D N i (d+1) n w := by
        constructor <;> simp [w, v, probe, srun, execB, upd, h.mem, h.off, h.cur,
          h.link, h.one, h.found, h.left, h.ptr, nx, Nat.add_assoc, candidate]
      have step {u c} (e : Eval scan w u c) : Eval scan s u (mk 8 2 0 3 + c) := by
        refine recost (.w_nz nz (.seq ep (.ifz_z (vf.trans z) .basic)) e) ?_
        exact congrArg (· + c) (by simp_cost)
      have past' : ∀ t, t < d+1 → flag m D (candidate N i t) = 0 := by
        intro t ht
        by_cases eq : t = d
        · exact eq ▸ z
        · exact past t (by omega)
      rcases ih (d+1) w hw (by omega) past' with
        ⟨k,u,lt,first,e,out⟩ | ⟨all,u,e,out⟩
      · have dk : d+1 ≤ k := Nat.le_of_not_gt fun hk => first.1 (past' k hk)
        refine .inl ⟨k,u,lt,first,?_,out⟩
        refine recost (step e) ?_
        apply cost_ext <;> simp [mk] <;> omega
      · refine .inr ⟨all,u,?_,out⟩
        refine recost (step e) ?_
        apply cost_ext <;> simp [mk] <;> omega
    · let u := srun accept v
      have ea : Eval accept v u (mk 3 0 1 0) := by
        exact recost (straight_eval accept rfl v) (by simp_cost)
      have stop : u.regs 21 = 0 := rfl
      have e : Eval scan s u (mk 12 2 1 5) :=
        recost (.w_nz nz (.seq ep (.ifz_nz (by rw [vf]; exact z) ea)) (.w_z stop)) (by simp_cost)
      refine .inl ⟨d,u,by omega,⟨z,past⟩,?_,rfl,vp,?_⟩
      · refine recost e ?_
        apply cost_ext <;> simp [mk] <;> omega
      · change upd s.mem (s.regs 16) (v.regs 17) = _
        rw [h.mem, h.cur, vp]

/-- Every task, including the current one, is considered within the budget. -/
theorem covers {N i j : Nat} (hi : i < N) (hj : j < N) :
    ∃ k, k < N ∧ candidate N i k = j := by
  refine ⟨(j + N - (i+1)) % N, Nat.mod_lt _ (by omega), ?_⟩
  unfold candidate
  rw [Nat.add_right_comm, Nat.add_mod_mod, show i+1+(j+N-(i+1)) = j+N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Exact Form ISA cost after `k` blocked successors and one successful probe. -/
def hitCost (k : Nat) := mk (8*k+18) (2*k+3) 1 (3*k+5)

def missCost (N : Nat) := mk (8*N+7) (2*N+1) 0 (3*N+1)

/-- Source and compiled executions agree, including the entire cost vector. -/
def Ran (s u : MSt) (c : Cost Res) : Prop :=
  Eval (gen schedule) s u c ∧
  Steps (compile (gen schedule)) 0 s (compile (gen schedule)).length u c

private theorem ran {s u c} (e : Eval (gen schedule) s u c) : Ran s u c :=
  ⟨e, sys_correct schedule e⟩

def Selected (s u : MSt) (j : Nat) : Prop :=
  u.regs 20 = 1 ∧ u.regs 17 = rec j ∧ u.mem = upd s.mem CUR (rec j)

def Idle (s u : MSt) : Prop :=
  u.regs 20 = 0 ∧ u.regs 17 = s.mem CUR ∧ u.mem = s.mem

/-- Total dichotomy. The first probe is the successor, the last is `i` itself.
Both outcomes include the exact memory frame, even for non-Boolean flags. -/
theorem schedule_spec {N i : Nat} (s : MSt) (hn : s.regs 0 = N)
    (hr : Ring N s.mem) (hi : i < N) (hc : s.mem CUR = rec i) :
    (∃ k u, k < N ∧ First s.mem (s.regs 1) N i k ∧
      Ran s u (hitCost k) ∧ Selected s u (candidate N i k)) ∨
    ((∀ j, j < N → flag s.mem (s.regs 1) j = 0) ∧
      ∃ u, Ran s u (missCost N) ∧ Idle s u) := by
  let v := srun setup s
  have init : Eval setup s v (mk 6 1 0 0) := recost (straight_eval setup rfl s) (by simp_cost)
  have inv : Inv s.mem (s.regs 1) N i 0 N v := by
    constructor <;> simp [v, setup, srun, execB, upd, hn, hc, Nat.mod_eq_of_lt hi]
  rcases scan_spec hr hi N 0 v inv (by omega) (by simp) with
    ⟨k,u,lt,first,e,out⟩ | ⟨all,u,e,hf,hp,hm⟩
  · refine .inl ⟨k,u,lt,first,ran ?_,out⟩
    rw [code]
    refine recost (.seq init e) ?_
    apply cost_ext <;> simp [hitCost, mk] <;> omega
  · refine .inr ⟨?_,u,ran ?_,hf,hp.trans hc.symm,hm⟩
    · intro j hj
      obtain ⟨k,lt,rfl⟩ := covers hi hj
      exact all k lt
    · rw [code]
      refine recost (.seq init e) ?_
      apply cost_ext <;> simp [missCost, mk] <;> omega

theorem selection {N i : Nat} (s : MSt) (hn : s.regs 0 = N)
    (hr : Ring N s.mem) (hi : i < N) (hc : s.mem CUR = rec i)
    (ready : ∃ j, j < N ∧ flag s.mem (s.regs 1) j ≠ 0) :
    ∃ k u, k < N ∧ First s.mem (s.regs 1) N i k ∧
      Ran s u (hitCost k) ∧ Selected s u (candidate N i k) := by
  rcases schedule_spec s hn hr hi hc with hit | ⟨all,_⟩
  · exact hit
  · obtain ⟨j,hj,nz⟩ := ready
    exact False.elim (nz (all j hj))

theorem no_ready {N i : Nat} (s : MSt) (hn : s.regs 0 = N)
    (hr : Ring N s.mem) (hi : i < N) (hc : s.mem CUR = rec i)
    (blocked : ∀ j, j < N → flag s.mem (s.regs 1) j = 0) :
    ∃ u, Ran s u (missCost N) ∧ Idle s u := by
  rcases schedule_spec s hn hr hi hc with ⟨k,_,_,first,_⟩ | ⟨_,miss⟩
  · exact False.elim (first.1 (blocked _ (Nat.mod_lt _ (by omega))))
  · exact miss

/-- In either case all records, flags and unrelated memory survive. -/
theorem isolated {s u : MSt} {N : Nat} (hr : Ring N s.mem)
    (out : (∃ j, Selected s u j) ∨ Idle s u) :
    (∀ a, a ≠ CUR → u.mem a = s.mem a) ∧ Ring N u.mem ∧
    ∀ D j, flag u.mem D j = flag s.mem D j := by
  have frame : ∀ a, a ≠ CUR → u.mem a = s.mem a := by
    intro a ha
    rcases out with ⟨_,_,_,hm⟩ | ⟨_,_,hm⟩
    · simp [hm, upd, ha]
    · rw [hm]
  refine ⟨frame, fun j hj => ?_, fun D j => frame _ ?_⟩
  · rw [frame _ (by unfold rec TT CUR; omega), hr j hj]
  · unfold rec TT CUR; omega

private def keeps (r : Nat) : Stmt → Prop
  | .basic b => ∀ s, (execB b s).regs r = s.regs r
  | .seq a b | .ifz _ a b => keeps r a ∧ keeps r b
  | .whilenz _ a => keeps r a
  | .asm _ => False

private theorem kept {p s u c} (r : Nat) (e : Eval p s u c) :
    keeps r p → u.regs r = s.regs r := by
  induction e with
  | basic => exact fun h => h _
  | seq _ _ a b => exact fun h => (b h.2).trans (a h.1)
  | ifz_z _ _ a => exact fun h => a h.1
  | ifz_nz _ _ b => exact fun h => b h.2
  | w_z => exact fun _ => rfl
  | w_nz _ _ _ a b => exact fun h => (b h).trans (a h)
  | asm => exact fun h => False.elim h

theorem register_frame {s u c} (h : Ran s u c) (r : Nat) (outside : r < 16 ∨ 24 < r) :
    u.regs r = s.regs r := by
  apply kept r h.1
  simp [code, setup, scan, probe, accept, keeps, execB, upd,
    show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega,
    show r ≠ 19 by omega, show r ≠ 20 by omega, show r ≠ 21 by omega,
    show r ≠ 22 by omega, show r ≠ 23 by omega, show r ≠ 24 by omega]

/-- N=3, current=1, probe order 2,0,1. Arguments are flags in task order. -/
def sample (a b c : Nat) : MSt :=
  ⟨fun | 0 => 3 | 1 => 12 | _ => 0,
   fun | 60 => 68 | 67 => 68 | 71 => 72 | 75 => 64
       | 76 => a | 80 => b | 84 => c | _ => 0⟩

private def checkSample (a b c : Nat) :=
  (run schedule (sample a b c) 16).map fun (u, cost) =>
    (u.regs 20, u.regs 17, u.mem CUR, cost.get .instr)

#guard checkSample 1 1 0 == some (1, 64, 64, 26)
#guard checkSample 0 0 0 == some (0, 68, 68, 31)
#guard checkSample 0 7 0 == some (1, 68, 68, 34)
#guard checkSample 1 1 2 == some (1, 72, 72, 18)

end FormLang.Sys.KReady
