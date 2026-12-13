import FormLang.Sys.KMap
import FormLang.Sys.ByteMem

/-! Serialized supervisor calls. The trusted entry point selects a process,
not a user-supplied root. r0..3 = claimed PID, virtual index, physical frame,
expected frame epoch. Two processes per tenant. GP words 8..23 hold tables,
32..47 reverse owners (absolute PTE slot, zero free), 48..63 epochs. Frames
64..79 are logical physical words in the KMap model. Only the supervisor
writes metadata. Revoke consumes the epoch, with no wrap. -/
namespace FormLang.Sys.KOwnedMap
open Isa
abbrev Proc := Fin 4
abbrev Mem := Nat → Nat
def tenant (i : Proc) := i.val / 2
def root (i : Proc) := 8 + 4*i.val
def slot (i : Proc) (v : Nat) := root i + v
def lo (i : Proc) := 64 + 8*tenant i
def Owns (i : Proc) (p : Nat) := lo i ≤ p ∧ p < lo i + 8
def owner (p : Nat) := p - 32
def epoch (p : Nat) := p - 16
def limit : Nat := 2^64 - 1

def Bounds (i : Proc) (s : MSt) : Prop :=
  s.regs 0 = i.val ∧ s.regs 1 < 4 ∧ Owns i (s.regs 2) ∧ s.regs 3 < limit

def Match (i : Proc) (put : Bool) (s : MSt) : Prop :=
  let a := slot i (s.regs 1)
  let p := s.regs 2
  s.mem a = (if put then 0 else p) ∧ s.mem (owner p) = (if put then 0 else a) ∧
    s.mem (epoch p) = s.regs 3

def Allowed (i : Proc) (put : Bool) (s : MSt) := Bounds i s ∧ Match i put s

def update (i : Proc) (put : Bool) (s : MSt) : Mem :=
  let a := slot i (s.regs 1)
  let p := s.regs 2
  let m := upd s.mem a (if put then p else 0)
  let n := upd m (owner p) (if put then a else 0)
  if put then n else upd n (epoch p) (s.regs 3 + 1)

def Result (i : Proc) (put : Bool) (s t : MSt) : Prop :=
  (Allowed i put s ∧ t.regs 16 = 1 ∧ t.mem = update i put s) ∨
  (¬ Allowed i put s ∧ t.regs 16 = 0 ∧ t.mem = s.mem)

private def block (bs : List Basic) := bs.foldl (fun c b => Stmt.seq c (.basic b)) .skip

-- Subtract each discrepancy from a saturating one-bit accumulator.
private def setup (i : Proc) := block [
  .li 16 1, .li 17 i.val, .sub 18 0 17, .sub 16 16 18, .sub 18 17 0, .sub 16 16 18,
  .li 17 3, .sub 18 1 17, .sub 16 16 18,
  .li 17 (lo i), .sub 18 17 2, .sub 16 16 18,
  .li 17 (lo i+7), .sub 18 2 17, .sub 16 16 18,
  .li 17 (limit-1), .sub 18 3 17, .sub 16 16 18,
  .li 19 0, .add 19 3 19, .li 0 (root i), .li 3 (lo i), .li 4 (lo i+8), .li 5 4]

private def check (put : Bool) := block [
  .li 17 32, .sub 20 2 17, .li 17 16, .sub 21 2 17,
  .add 18 0 1, .ld 17 18, .li 16 1,
  .li 5 0, .sub 4 17 (if put then 5 else 2), .sub 16 16 4,
  .sub 4 (if put then 5 else 2) 17, .sub 16 16 4,
  .ld 17 20, .sub 4 17 (if put then 5 else 18), .sub 16 16 4,
  .sub 4 (if put then 5 else 18) 17, .sub 16 16 4,
  .ld 17 21, .sub 4 17 19, .sub 16 16 4, .sub 4 19 17, .sub 16 16 4,
  .li 5 4, .li 4 8, .add 4 3 4]

private def finish (put : Bool) := if put then block [.add 17 0 1, .st 20 17]
  else block [.li 17 0, .st 20 17, .li 17 1, .add 19 19 17, .st 21 19]

def program (i : Proc) (put : Bool) : Stmt :=
  .seq (setup i) (.ifz 16 .skip (.seq (check put) (.ifz 16 .skip
    (.seq (KMap.code put) (finish put)))))

def code (i : Proc) (put : Bool) := compile (program i put)

set_option maxHeartbeats 2000000
private def ready (i : Proc) (put : Bool) (s : MSt) :=
  srun (check put) (srun (setup i) s)

private theorem first (i : Proc) (s : MSt) :
    (srun (setup i) s).regs 16 ≠ 0 ↔ Bounds i s := by
  simp [setup, block, srun, execB, upd, Bounds, Owns, limit]
  omega

private theorem second (i : Proc) (put : Bool) (s : MSt) :
    (ready i put s).regs 16 ≠ 0 ↔ Match i put s := by
  cases put <;> simp [ready, setup, check, block, srun, execB, upd, Match, slot, owner, epoch] <;> omega

private theorem commit (i : Proc) (put : Bool) (s : MSt) (h : Bounds i s) :
    ∃ t c, Eval (.seq (KMap.code put) (finish put)) (ready i put s) t c ∧
      t.regs 16 = 1 ∧ t.mem = update i put s := by
  let u := ready i put s
  have ok : KMap.accepted put u = true := by
    have pos : 0 < s.regs 2 := by have := h.2.2.1.1; unfold lo at this; omega
    change (decide (s.regs 1 < 4) && (!put || decide (0 < s.regs 2 ∧ lo i ≤ s.regs 2 ∧ s.regs 2 < lo i + 8))) = true
    simp [h.2.1, pos, h.2.2.1.1, h.2.2.1.2]
  obtain ⟨v,e,r⟩ := KMap.run put u
  refine ⟨_,_,.seq e (straight_eval (finish put) (by cases put <;> rfl) v), ?_, ?_⟩
  · cases put <;> exact (r.success ok).1
  · have m := r.2.2
    simp only [ok, ite_true] at m
    cases put
    · change upd (upd v.mem (v.regs 20) 0) (v.regs 21) (v.regs 19 + 1) = _
      rw [m, r.1 20 (by decide), r.1 21 (by decide), r.1 19 (by decide)]
      rfl
    · change upd v.mem (v.regs 20) (v.regs 0 + v.regs 1) = _
      rw [m, r.1 20 (by decide), r.1 0 (by decide), r.1 1 (by decide)]
      rfl

theorem total (i : Proc) (put : Bool) (s : MSt) :
    ∃ t c, Steps (code i put) 0 s (code i put).length t c ∧ Result i put s t := by
  suffices ∃ t c, Eval (program i put) s t c ∧ Result i put s t by
    obtain ⟨_,_,e,r⟩ := this
    exact ⟨_,_,compile_run e,r⟩
  have pre := straight_eval (setup i) rfl s
  have chk := straight_eval (check put) (by cases put <;> rfl) (srun (setup i) s)
  by_cases b : Bounds i s
  · have z := (first i s).mpr b
    by_cases a : Match i put s
    · obtain ⟨_,_,e,r⟩ := commit i put s b
      exact ⟨_,_,.seq pre (.ifz_nz z (.seq chk (.ifz_nz ((second i put s).mpr a) e))),
        .inl ⟨⟨b,a⟩,r⟩⟩
    · have h := Classical.byContradiction (mt (second i put s).mp a)
      exact ⟨_,_,.seq pre (.ifz_nz z (.seq chk (.ifz_z h (eval_skip _)))),
        .inr ⟨fun x => a x.2,h,rfl⟩⟩
  · have h := Classical.byContradiction (mt (first i s).mp b)
    exact ⟨_,_,.seq pre (.ifz_z h (eval_skip _)),.inr ⟨fun x => b x.1,h,rfl⟩⟩

theorem contract {i put s t c} (e : Steps (code i put) 0 s (code i put).length t c) :
    Result i put s t := by
  obtain ⟨_,_,run,h⟩ := total i put s
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) e run
  exact h

private theorem frameRange {i p} (h : Owns i p) : 64 ≤ p ∧ p < 80 := by
  unfold Owns lo tenant at h
  omega

private theorem tableRange (i : Proc) {v} (h : v < 4) : 8 ≤ slot i v ∧ slot i v < 24 := by
  unfold slot root
  omega

private theorem slotEq {i j : Proc} {v w : Nat} (hv : v < 4) (hw : w < 4)
    (h : slot i v = slot j w) : i = j ∧ v = w := by
  unfold slot root at h
  have e : i.val = j.val := by omega
  exact ⟨Fin.ext e, by omega⟩

structure Safe (m : Mem) : Prop where
  forward : ∀ i v, v < 4 → m (slot i v) ≠ 0 →
    Owns i (m (slot i v)) ∧ m (owner (m (slot i v))) = slot i v
  reverse : ∀ p, 64 ≤ p → p < 80 → m (owner p) ≠ 0 →
    ∃ i v, v < 4 ∧ m (owner p) = slot i v ∧ m (slot i v) = p

theorem initial {m : Mem} (tables : ∀ a, 8 ≤ a → a < 24 → m a = 0)
    (ledger : ∀ a, 32 ≤ a → a < 48 → m a = 0) : Safe m := by
  constructor
  · intro i v hv h
    exact absurd (tables _ (tableRange i hv).1 (tableRange i hv).2) h
  · intro p hp hq h
    exact absurd (ledger _ (by unfold owner; omega) (by unfold owner; omega)) h

variable {i : Proc} {put : Bool} {s t : MSt}

private theorem pte (b : Bounds i s) (j : Proc) {v} (hv : v < 4) :
    update i put s (slot j v) = if slot j v = slot i (s.regs 1) then
      (if put then s.regs 2 else 0) else s.mem (slot j v) := by
  have := tableRange j hv
  have hp := frameRange b.2.2.1
  have a : slot j v ≠ owner (s.regs 2) := by unfold owner; omega
  have d : slot j v ≠ epoch (s.regs 2) := by unfold epoch; omega
  cases put <;> simp [update, upd, a, d]

private theorem ledger (b : Bounds i s) {p} (hp : 64 ≤ p) (hq : p < 80) :
    update i put s (owner p) = if p = s.regs 2 then
      (if put then slot i (s.regs 1) else 0) else s.mem (owner p) := by
  have := tableRange i b.2.1
  have hr := frameRange b.2.2.1
  have a : owner p ≠ slot i (s.regs 1) := by unfold owner; omega
  have d : owner p ≠ epoch (s.regs 2) := by unfold owner epoch; omega
  have e : owner p = owner (s.regs 2) ↔ p = s.regs 2 := by unfold owner; omega
  cases put <;> simp [update, upd, a, d, e]

private theorem preserve (hs : Safe s.mem) (h : Allowed i put s) : Safe (update i put s) := by
  obtain ⟨b,ma,mo,_⟩ := h
  have hr := frameRange b.2.2.1
  have ht := tableRange i b.2.1
  constructor
  · intro j v hv nz
    rw [pte b j hv] at nz ⊢
    by_cases e : slot j v = slot i (s.regs 1)
    · obtain ⟨rfl,rfl⟩ := slotEq hv b.2.1 e
      cases put
      · simp at nz
      · simp [b.2.2.1, ledger b hr.1 hr.2]
    · rw [ite_eq_right e] at nz ⊢
      obtain ⟨own,back⟩ := hs.forward _ _ hv nz
      have r := frameRange own
      have ne : s.mem (slot j v) ≠ s.regs 2 := by
        intro eq
        rw [eq,mo] at back
        have := tableRange j hv
        split at back <;> omega
      exact ⟨own, by rw [ledger b r.1 r.2, ite_eq_right ne, back]⟩
  · intro p hp hq nz
    rw [ledger b hp hq] at nz ⊢
    by_cases e : p = s.regs 2
    · subst p
      cases put
      · simp at nz
      · exact ⟨i,_,b.2.1,by simp,by simp [pte b i b.2.1]⟩
    · rw [ite_eq_right e] at nz ⊢
      obtain ⟨j,v,hv,o,f⟩ := hs.reverse _ hp hq nz
      have ne : slot j v ≠ slot i (s.regs 1) := by
        intro eq
        rw [eq,ma] at f
        split at f <;> omega
      exact ⟨j,v,hv,o,by rw [pte b j hv, ite_eq_right ne,f]⟩

/-- Any finite prefix of completed ISA calls, with fresh arbitrary registers
and entry choice at each boundary. No success or well-formed request premise. -/
inductive Prefix (start : Mem) : Mem → Prop where
  | nil : Prefix start start
  | call {i put s t c} : Prefix start s.mem →
      Steps (code i put) 0 s (code i put).length t c → Prefix start t.mem

theorem Prefix.safe {m n} (p : Prefix m n) (h : Safe m) : Safe n := by
  induction p with
  | nil => exact h
  | call _ e ih =>
    rcases contract e with ⟨a,_,eq⟩ | ⟨_,_,eq⟩
    · rw [eq]; exact preserve ih a
    · rw [eq]; exact ih

theorem Safe.unique {m} (h : Safe m) {j : Proc} {v w p : Nat} (hv : v < 4) (hw : w < 4)
    (nz : p ≠ 0) (a : m (slot i v) = p) (b : m (slot j w) = p) : i = j ∧ v = w := by
  have x := (h.forward i v hv (by omega)).2
  have y := (h.forward j w hw (by omega)).2
  rw [a] at x
  rw [b] at y
  exact slotEq hv hw (x.symm.trans y)

theorem reject (r : Result i put s t) (bad : ¬ Allowed i put s) :
    t.regs 16 = 0 ∧ t.mem = s.mem := (r.resolve_left (fun a => bad a.1)).2

theorem crossTenant {j : Proc} (r : Result i put s t) (diff : tenant i ≠ tenant j)
    (foreign : Owns j (s.regs 2)) : t.regs 16 = 0 ∧ t.mem = s.mem := by
  apply reject r
  intro a
  have own := a.1.2.2.1
  unfold Owns lo at own foreign
  omega

theorem doubleIssue (r : Result i true s t) (hs : Safe s.mem) {j : Proc} {v}
    (hv : v < 4) (live : s.mem (slot j v) = s.regs 2) : t.regs 16 = 0 ∧ t.mem = s.mem := by
  apply reject r
  intro a
  have := frameRange a.1.2.2.1
  have back := (hs.forward j v hv (by omega)).2
  rw [live,a.2.2.1] at back
  have := tableRange j hv
  simp at back
  omega

theorem revoke (r : Result i false s t) (ok : t.regs 16 = 1) :
    Tlb.walk (root i) t (s.regs 1) = 0 ∧ t.mem (owner (s.regs 2)) = 0 ∧
    t.mem (epoch (s.regs 2)) = s.regs 3 + 1 ∧ s.regs 3 + 1 ≤ limit := by
  rcases r with ⟨a,_,eq⟩ | ⟨_,bad,_⟩
  · have hr := frameRange a.1.2.2.1
    change t.mem (slot i _) = _ ∧ _
    rw [eq,pte a.1 i a.1.2.1,ledger a.1 hr.1 hr.2]
    simp [update, upd]
    exact a.1.2.2.2
  · omega

theorem Prefix.ownership {m n} (p : Prefix m n) (h : Safe m) {v f : Nat}
    (hv : v < 4) (nz : f ≠ 0) (live : n (slot i v) = f) :
    Owns i f ∧ n (owner f) = slot i v ∧
      ∀ j w, w < 4 → n (slot j w) = f → i = j ∧ v = w := by
  have hs := p.safe h
  have a := hs.forward i v hv (by omega)
  rw [live] at a
  exact ⟨a.1,a.2,fun _ _ hw b => hs.unique hv hw nz live b⟩

theorem Prefix.monotone {m n} (path : Prefix m n) {p} (hp : 64 ≤ p) (hq : p < 80) :
    m (epoch p) ≤ n (epoch p) := by
  induction path with
  | nil => exact Nat.le_refl _
  | @call i put s t c _ e ih =>
    rcases contract e with ⟨a,_,eq⟩ | ⟨_,_,eq⟩
    · have := tableRange i a.1.2.1
      have hr := frameRange a.1.2.2.1
      have x : epoch p ≠ slot i (s.regs 1) := by unfold epoch; omega
      have y : epoch p ≠ owner (s.regs 2) := by unfold epoch owner; omega
      rw [eq]
      cases put <;> simp [update, upd, x, y]
      · split
        · rename_i he
          rw [he,a.2.2.2] at ih
          rw [he]
          omega
        · exact ih
      · exact ih
    · rw [eq]; exact ih

/-- Even after arbitrary intervening completed calls, an old ticket cannot
revoke a reissued mapping or issue the frame again. -/
theorem stale {u v : MSt} {j : Proc} (r : Result i false s t) (ok : t.regs 16 = 1)
    (path : Prefix t.mem u.mem) (same : u.regs 2 = s.regs 2) (old : u.regs 3 = s.regs 3)
    (next : Result j put u v) : v.regs 16 = 0 ∧ v.mem = u.mem := by
  apply reject next
  intro a
  have hr := frameRange a.1.2.2.1
  have h := path.monotone hr.1 hr.2
  rw [a.2.2.2, same, (revoke r ok).2.2.1, old] at h
  omega

theorem otherProcess {j : Proc} (r : Result i put s t) (ne : j ≠ i) {v} (hv : v < 4) :
    Tlb.walk (root j) t v = Tlb.walk (root j) s v := by
  change t.mem (slot j v) = s.mem (slot j v)
  rcases r with ⟨a,_,eq⟩ | ⟨_,_,eq⟩
  · rw [eq,pte a.1 j hv,ite_eq_right (fun e => ne (slotEq hv a.1.2.1 e).1)]
  · rw [eq]

open ByteMem

/-- A rejected request cannot even read metadata until the caller and both
indices are checked. Stores require the complete protocol precondition. -/
def Guard (i : Proc) (put : Bool) (s : MSt) : Basic → MSt → Prop
  | .ld _ a, u => Bounds i s ∧ (u.regs a = slot i (s.regs 1) ∨
      u.regs a = owner (s.regs 2) ∨ u.regs a = epoch (s.regs 2))
  | .st a _, u => Allowed i put s ∧ (u.regs a = slot i (s.regs 1) ∨
      u.regs a = owner (s.regs 2) ∨ (put = false ∧ u.regs a = epoch (s.regs 2)))
  | .ldw .., _ | .stw .., _ => False
  | _, _ => True

private theorem guardedMap (a : Allowed i put s) :
    ∃ t c, GEval (Guard i put s) (KMap.code put) (ready i put s) t c ∧
      KMap.Result put (ready i put s) t := by
  let u := ready i put s
  have pre := gstraight (g := Guard i put s) (KMap.check put) u (by
    cases put <;> simp [KMap.check,GOk,Guard])
  suffices ∃ t c, GEval (Guard i put s) (KMap.code put) u t c by
    obtain ⟨t,c,g⟩ := this
    obtain ⟨_,e,r⟩ := KMap.run put u
    obtain ⟨rfl,_⟩ := Eval.det g.eval e
    exact ⟨_,_,g,r⟩
  by_cases z : (srun (KMap.check put) u).regs 16 = 0
  · exact ⟨_,_,.seq pre (.ifz_z z .skip)⟩
  · refine ⟨_,_,.seq pre (.ifz_nz z (gstraight _ _ ?_))⟩
    cases put <;> simp [KMap.writePte,GOk,Guard,a,srun,execB,upd,KMap.check,u,ready,
      check,setup,block,slot]

theorem guarded {c} (run : Steps (code i put) 0 s (code i put).length t c) :
    GEval (Guard i put s) (program i put) s t c := by
  suffices ∃ v d, GEval (Guard i put s) (program i put) s v d by
    obtain ⟨_,_,g⟩ := this
    obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run (compile_run g.eval)
    exact g
  have pre := gstraight (g := Guard i put s) (setup i) s (by simp [setup,block,GOk,Guard])
  by_cases b : Bounds i s
  · have z := (first i s).mpr b
    have chk := gstraight (g := Guard i put s) (check put) (srun (setup i) s) (by
      simp [check,setup,block,GOk,Guard,b,srun,execB,upd,slot,owner,epoch])
    by_cases m : Match i put s
    · have a : Allowed i put s := ⟨b,m⟩
      obtain ⟨v,_,g,r⟩ := guardedMap a
      refine ⟨_,_,.seq pre (.ifz_nz z (.seq chk (.ifz_nz ((second i put s).mpr m)
        (.seq g (gstraight _ _ ?_)))))⟩
      have x : v.regs 20 = owner (s.regs 2) := r.1 20 (by decide)
      have y : v.regs 21 = epoch (s.regs 2) := r.1 21 (by decide)
      have w : v.regs 0 + v.regs 1 = slot i (s.regs 1) := by
        rw [r.1 0 (by decide), r.1 1 (by decide)]; rfl
      cases put <;> simp [finish,block,GOk,Guard,a,srun,execB,upd,x,y,w]
    · exact ⟨_,_,.seq pre (.ifz_nz z (.seq chk (.ifz_z
        (Classical.byContradiction (mt (second i put s).mp m)) .skip)))⟩
  · exact ⟨_,_,.seq pre (.ifz_z (Classical.byContradiction (mt (first i s).mp b)) .skip)⟩

end FormLang.Sys.KOwnedMap
