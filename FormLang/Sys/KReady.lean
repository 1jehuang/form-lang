import FormLang.Sys.Exec
import FormLang.Sys.TenantTable

/-!
Bounded round robin over `Kernel.Ring`. Word 60 points to the current record.
r0 = N, r1 = flag displacement D (use 4*N for a shadow table). Record j at
64+4*j has its usual next pointer at +3 and a runtime flag at +D, zero blocked.
Only r16..24 are scratch. r20 reports success, r17 is the resulting current
pointer. A miss does not store. The caller can invoke the same code again.
-/
namespace FormLang.Sys.KReady
open Isa Sys Kernel

-- Statement witness for KernelReady.form.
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

def schedule : Stmt := .seq setup scan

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

-- A blocked probe adds one per-probe charge, leaving the terminal cost unchanged.
private theorem probe_count (n a t : Nat) : a + (a*n+t) = a*(n+1)+t := by
  rw [← Nat.add_assoc, Nat.add_comm a (a*n), Nat.mul_succ]

-- Probing advances the pointer and reads its flag, leaving the counter alone.
private theorem probe_spec {m D N i d n s} (hr : Ring N m) (hi : i < N)
    (h : Inv m D N i d n s) :
    ∃ v, Eval probe s v (mk 4 2 0 0) ∧ Inv m D N i (d+1) n v ∧
      v.regs 24 = flag m D (candidate N i d) := by
  have next : s.mem (s.regs 17 + s.regs 18) = rec (candidate N i d) := by
    rw [h.mem, h.ptr, h.link, hr _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)), Nat.mod_add_mod]
    rfl
  refine ⟨_, recost (.seq (.seq (.seq .basic .basic) .basic) .basic) (by simp_cost),
    ⟨h.mem, h.off, h.cur, next, h.link, h.one, h.found, h.left⟩, ?_⟩
  change s.mem (s.mem (s.regs 17 + s.regs 18) + s.regs 1) = _
  rw [next, h.mem, h.off]; rfl

private theorem accept_spec {m D N i d n v} (h : Inv m D N i (d+1) n v) :
    ∃ u, Eval accept v u (mk 3 0 1 0) ∧ u.regs 21 = 0 ∧
      u.regs 20 = 1 ∧ u.regs 17 = rec (candidate N i d) ∧
      u.mem = upd m CUR (rec (candidate N i d)) := by
  refine ⟨_, recost (.seq (.seq .basic .basic) .basic) (by simp_cost), rfl, rfl, h.ptr, ?_⟩
  change upd v.mem (v.regs 16) (v.regs 17) = _
  rw [h.mem, h.cur, h.ptr]; rfl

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
    obtain ⟨v, ep, hv, vf⟩ := probe_spec hr hi h
    have nz : s.regs 21 ≠ 0 := h.left ▸ Nat.succ_ne_zero n
    by_cases z : flag m D (candidate N i d) = 0
    · let w := execB (.sub 21 21 19) v
      have hw : Inv m D N i (d+1) n w := by
        refine ⟨hv.mem, hv.off, hv.cur, hv.ptr, hv.link, hv.one, hv.found, ?_⟩
        change v.regs 21 - v.regs 19 = n
        rw [hv.left, hv.one, Nat.succ_sub_one]
      have step {u c} (e : Eval scan w u c) : Eval scan s u (mk 8 2 0 3 + c) := by
        refine recost (.w_nz nz (.seq ep (.ifz_z (vf.trans z) .basic)) e) ?_
        exact congrArg (· + c) (by simp_cost)
      have past' : ∀ t, t < d+1 → flag m D (candidate N i t) = 0 := by
        intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
        · exact past t lt
        · exact z
      rcases ih (d+1) w hw ((Nat.succ_add d n).trans len) past' with
        ⟨k,u,lt,first,e,out⟩ | ⟨all,u,e,out⟩
      · have dk : d+1 ≤ k := Nat.le_of_not_gt fun hk => first.1 (past' k hk)
        refine .inl ⟨k,u,lt,first,?_,out⟩
        refine recost (step e) ?_
        have rem : k-d = k-(d+1)+1 := by
          rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt dk)]
        rw [rem]
        exact cost_ext (probe_count _ 8 12) (probe_count _ 2 2) rfl (probe_count _ 3 5) rfl
      · refine .inr ⟨all,u,?_,out⟩
        refine recost (step e) ?_
        exact cost_ext (probe_count n 8 1) (probe_count n 2 0) rfl (probe_count n 3 1) rfl
    · obtain ⟨u, ea, stop, out⟩ := accept_spec hv
      have e : Eval scan s u (mk 12 2 1 5) :=
        recost (.w_nz nz (.seq ep (.ifz_nz (by rw [vf]; exact z) ea)) (.w_z stop)) (by simp_cost)
      have lt := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.succ_pos n)) len
      refine .inl ⟨d,u,lt,⟨z,past⟩,?_,out⟩
      rw [Nat.sub_self]; exact e

/-- Every task, including the current one, is considered within the budget. -/
theorem covers {N i j : Nat} (hi : i < N) (hj : j < N) :
    ∃ k, k < N ∧ candidate N i k = j := by
  refine ⟨(j + N - (i+1)) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt hi), ?_⟩
  unfold candidate
  have le : i+1 ≤ j+N := Nat.le_trans hi (Nat.le_add_left N j)
  rw [Nat.add_right_comm, Nat.add_mod_mod, Nat.add_sub_of_le le,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Exact Form ISA cost after `k` blocked successors and one successful probe. -/
def hitCost (k : Nat) := mk (8*k+18) (2*k+3) 1 (3*k+5)

def missCost (N : Nat) := mk (8*N+7) (2*N+1) 0 (3*N+1)

/-- Source and compiled executions agree, including the entire cost vector. -/
def Ran (s u : MSt) (c : Cost Res) : Prop :=
  Eval schedule s u c ∧
  Steps (compile schedule) 0 s (compile schedule).length u c

private theorem ran {s u c} (e : Eval schedule s u c) : Ran s u c :=
  ⟨e, compile_run e⟩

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
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, hn⟩
    change s.mem CUR = rec (i % N)
    rw [Nat.mod_eq_of_lt hi, hc]
  rcases scan_spec hr hi N 0 v inv (Nat.zero_add N) (by simp) with
    ⟨k,u,lt,first,e,out⟩ | ⟨all,u,e,hf,hp,hm⟩
  · refine .inl ⟨k,u,lt,first,ran ?_,out⟩
    rw [schedule]
    refine recost (.seq init e) ?_
    exact cost_ext (Nat.add_left_comm 6 (8*k) 12) (Nat.add_left_comm 1 (2*k) 2)
      rfl (Nat.zero_add (3*k+5)) rfl
  · refine .inr ⟨?_,u,ran ?_,hf,hp.trans hc.symm,hm⟩
    · intro j hj
      obtain ⟨k,lt,rfl⟩ := covers hi hj
      exact all k lt
    · rw [schedule]
      refine recost (.seq init e) ?_
      exact cost_ext (Nat.add_left_comm 6 (8*N) 1) (Nat.add_comm 1 (2*N))
        rfl (Nat.zero_add (3*N+1)) rfl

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
  · exact False.elim (first.1 (blocked _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))))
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
  have addr (j D : Nat) : rec j + D ≠ CUR := by
    apply Nat.ne_of_gt
    calc
      CUR < TT := by decide
      _ ≤ rec j := Nat.le_add_right TT (4*j)
      _ ≤ rec j + D := Nat.le_add_right _ _
  exact ⟨frame, fun j hj => (frame _ (addr j 3)).trans (hr j hj), fun D j => frame _ (addr j D)⟩

private def keeps (r : Nat) : Stmt → Prop
  | .basic b => ∀ s, (execB b s).regs r = s.regs r
  | .seq a b | .ifz _ a b => keeps r a ∧ keeps r b
  | .whilenz _ a => keeps r a
  | .asm _ => False

private theorem kept {p s u c} (r : Nat) (e : Eval p s u c) :
    keeps r p → u.regs r = s.regs r := by
  induction e <;> rw [keeps]
  case basic => exact fun h => h _
  case seq a b => exact fun h => (b h.2).trans (a h.1)
  case ifz_z a => exact fun h => a h.1
  case ifz_nz b => exact fun h => b h.2
  case w_z => exact fun _ => rfl
  case w_nz a b => rw [keeps] at b; exact fun h => (b h).trans (a h)
  case asm => exact fun h => False.elim h

theorem register_frame {s u c} (h : Ran s u c) (r : Nat) (outside : r < 16 ∨ 24 < r) :
    u.regs r = s.regs r := by
  apply kept r h.1
  have ne (k : Nat) (lo : 16 ≤ k) (hi : k ≤ 24) : r ≠ k :=
    outside.elim (fun lt => Nat.ne_of_lt (Nat.lt_of_lt_of_le lt lo))
      (fun gt => Nat.ne_of_gt (Nat.lt_of_le_of_lt hi gt))
  simp (disch := decide) [schedule, setup, scan, probe, accept, keeps, execB, upd, ne]

/-- N=3, current=1, probe order 2,0,1. Arguments are flags in task order. -/
def sample (a b c : Nat) : MSt :=
  ⟨fun | 0 => 3 | 1 => 12 | _ => 0,
   fun | 60 => 68 | 67 => 68 | 71 => 72 | 75 => 64
       | 76 => a | 80 => b | 84 => c | _ => 0⟩

private def checkSample (a b c : Nat) :=
  (exec 16 schedule (sample a b c)).map fun (u, cost) =>
    (u.regs 20, u.regs 17, u.mem CUR, cost.get .instr)

#guard checkSample 1 1 0 == some (1, 64, 64, 26)
#guard checkSample 0 0 0 == some (0, 68, 68, 31)
#guard checkSample 0 7 0 == some (1, 68, 68, 34)
#guard checkSample 1 1 2 == some (1, 72, 72, 18)

end FormLang.Sys.KReady
