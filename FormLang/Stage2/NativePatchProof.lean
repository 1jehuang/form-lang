import FormLang.Stage2.SafeLink
import FormLang.Stage2.NativeBranch
import FormLang.Stage2.NativeBranchBounds
import FormLang.Stage2.NativeRuntime

namespace FormLang.Stage2.NativeBranch
open Isa NativeRuntime NativeBranchFormat Backend.Rv64

-- Lean core has no `open private` command. Resolve the actual production definitions.
open Lean in
local macro "branch%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeBranch 0 ++
    (`FormLang.Stage2.NativeBranch ++ n.getId)))

private def width (j : Bool) : Nat := if j then 19 else 11
private def half (j : Bool) : Nat := if j then 262144 else 1024
private def weight (j : Bool) (k : Nat) := 2 ^ ((branch% position) j k)

private def routed (j : Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => x / 2^k % 2 * weight j k + routed j x k

private def stepStmt (j : Bool) (k : Nat) (p : Stmt) : Stmt :=
  .seq (.seq (.seq p (.basic (.li 9 (2^k)))) (.basic (.sub 8 9 16)))
    (.ifz 8 (.seq (.seq (.basic (.sub 16 16 9)) (.basic (.li 9 (weight j k))))
      (.basic (.add 7 7 9))) .skip)

private def tailStmt (j : Bool) : Nat → Stmt → Stmt
  | 0, p => p
  | k+1, p => tailStmt j k (stepStmt j k p)

private def startStmt (j : Bool) (p : Stmt) : Stmt :=
  if j then .seq p (.basic (.li 7 0x6f))
  else .seq (.seq p (.basic (.li 7 0x63))) (NativeEncoding.fieldStmt 4 15 5)

private def negStmt (j : Bool) : Stmt :=
  .ifz 5 .skip (.seq (.basic (.li 9 (2*half j))) (.basic (.sub 16 9 16)))

private def acceptStmt (j : Bool) : Stmt :=
  .seq (tailStmt j (width j) (startStmt j (negStmt j))) (.basic (.st 14 7))

private def checkStmt (j : Bool) : Stmt :=
  .seq (.ifz 5 (.seq (.basic (.sub 16 15 14)) (.basic (.li 9 (half j-1))))
    (.seq (.basic (.sub 16 14 15)) (.basic (.li 9 (half j))))) (.basic (.sub 8 16 9))

def patchStmt (j : Bool) := Stmt.seq (checkStmt j) (.ifz 8 (acceptStmt j) rejectStmt)

theorem patch_branching (j : Bool) : branching (patchStmt j) = true := by
  cases j <;> decide +kernel

/-- Consecutive destinations reconstruct one contiguous field. -/
private theorem segment (j : Bool) (x k p n : Nat)
    (h : ∀ i : Fin n, weight j (k+i.val) = 2^(p+i.val)) :
    routed j x (k+n) = x / 2^k % 2^n * 2^p + routed j x k := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [← Nat.add_assoc, routed, ih (fun i => h i.castSucc),
      show weight j (k+n) = 2^(p+n) from h ⟨n,by omega⟩,
      Nat.pow_succ, Nat.mod_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.pow_add 2 p, Nat.add_mul]
    ac_rfl

private theorem scale (x n : Nat) : 4*x / (4*n) = x / n :=
  Nat.mul_div_mul_left _ _ (by decide)

private theorem small (x n : Nat) : 4*x / 2 % (2*n) = 2 * (x % n) := by
  rw [show 4*x = 2*(2*x) by omega, Nat.mul_div_cancel_left _ (by decide),Nat.mul_mod_mul_left]

private theorem b_route (x r : Nat) :
    0x63 + (r+5)*32768 + routed false x 11 = bWord (4*x) 0 (5+r) 0 := by
  rw [segment false x 10 31 1 (by decide +kernel),segment false x 9 7 1 (by decide +kernel),
    segment false x 3 25 6 (by decide +kernel),segment false x 0 9 3 (by decide +kernel),routed,bWord]
  simp only [Nat.reducePow,Nat.div_one,show 4*x/4096 = x/1024 from scale x 1024,
    show 4*x/32 = x/8 from scale x 8,show 4*x/2048 = x/512 from scale x 512,
    show 4*x/2%16 = 2*(x%8) from small x 8]
  omega

private theorem j_route (x : Nat) :
    0x6f + routed true x 19 = jWord (4*x) 0 := by
  rw [segment true x 18 31 1 (by decide +kernel),segment true x 10 12 8 (by decide +kernel),
    segment true x 9 20 1 (by decide +kernel),segment true x 0 22 9 (by decide +kernel),routed,jWord]
  simp only [Nat.reducePow,Nat.div_one,show 4*x/4096 = x/1024 from scale x 1024,
    show 4*x/1048576 = x/262144 from scale x 262144,show 4*x/2048 = x/512 from scale x 512,
    show 4*x/2%1024 = 2*(x%512) from small x 512]
  omega

private def Frame (s t : MSt) :=
  ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 16 → t.regs r = s.regs r

private theorem Frame.trans {s t u : MSt} (a : Frame s t) (b : Frame t u) : Frame s u :=
  fun r h i k l => (b r h i k l).trans (a r h i k l)

private theorem digit (x k : Nat) :
    x % 2^(k+1) = x % 2^k + 2^k * (x / 2^k % 2) := by
  rw [Nat.pow_succ,Nat.mod_mul]

private theorem step_run (j : Bool) (x k : Nat) (p : Stmt) (s : MSt)
    (rem : (brun p s).regs 16 = x % 2^(k+1)) :
    let t := brun (stepStmt j k p) s
    t.regs 16 = x % 2^k ∧ t.regs 7 = (brun p s).regs 7 + x / 2^k % 2 * weight j k ∧
    t.mem = (brun p s).mem ∧ Frame (brun p s) t := by
  have low := Nat.mod_lt x (Nat.pow_pos (n := k) (by decide : 0 < 2))
  rw [digit] at rem
  have bits := Nat.mod_lt (x / 2^k) (by decide : 0 < 2)
  have b : x / 2^k % 2 = 0 ∨ x / 2^k % 2 = 1 := by omega
  rcases b with b|b
  · simp only [b,Nat.mul_zero,Nat.add_zero] at rem
    have e : 2^k - x % 2^k ≠ 0 := by omega
    simp +contextual [stepStmt,brun,execB,upd,rem,e,b,Frame,Stmt.skip]
  · simp only [b,Nat.mul_one] at rem
    have e : 2^k - (x % 2^k + 2^k) = 0 := by omega
    simp +contextual [stepStmt,brun,execB,upd,rem,e,b,Frame]

private theorem scatter_run (j : Bool) (x n : Nat) (p : Stmt) (s : MSt)
    (rem : (brun p s).regs 16 = x % 2^n) :
    let t := brun (tailStmt j n p) s
    t.regs 7 = (brun p s).regs 7 + routed j x n ∧
    t.mem = (brun p s).mem ∧ Frame (brun p s) t := by
  induction n generalizing p with
  | zero => exact ⟨(Nat.add_zero _).symm,rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨r,a,m,f⟩ := step_run j x n p s rem
    obtain ⟨a',m',f'⟩ := ih _ r
    refine ⟨?_,m'.trans m,f.trans f'⟩
    rw [tailStmt,a',a,Nat.add_assoc,routed]

private def base (j : Bool) (r : Nat) : Nat :=
  if j then 0x6f else 0x63 + (r+5)*32768

private theorem prepared (j : Bool) (s : MSt)
    (sign : s.regs 5 = 0 ↔ s.regs 14 ≤ s.regs 15) :
    let u := brun (checkStmt j) s
    let t := brun (startStmt j (negStmt j)) u
    (u.regs 8 = 0 ↔ inRange (s.regs 14) (s.regs 15) (half j)) ∧
    t.regs 16 = residue (s.regs 14) (s.regs 15) (half j) ∧
    t.regs 7 = base j (s.regs 4) ∧ t.mem = s.mem ∧ Frame s t := by
  have field : ∀ st, brun (NativeEncoding.doubleStmt 15) st =
      srun (NativeEncoding.doubleStmt 15) st := straight_brun _ (by decide)
  by_cases h : s.regs 14 ≤ s.regs 15 <;> cases j <;>
    simp +contextual [startStmt,negStmt,checkStmt,brun,field,NativeEncoding.fieldStmt,
      NativeEncoding.double_run,execB,upd,Stmt.skip,sign,h,inRange,residue,base,Frame]

private theorem range_iff (j : Bool) (p t : Nat) :
    inRange p t (half j) ↔ fits (4 * ((t : Int) - p)) (if j then 21 else 13) = true := by
  cases j
  · exact branch_guard _ _
  · exact jump_guard _ _

private theorem residue_lt (j : Bool) (p t : Nat) (h : inRange p t (half j)) :
    residue p t (half j) < 2^(width j) := by
  unfold residue
  unfold inRange at h
  cases j <;> simp only [half,width,Bool.false_eq_true,↓reduceIte] at * <;>
    split <;> split at h <;> omega

private theorem routed_eq (j : Bool) (p t r : Nat) (hr : j = false → r ≤ 26)
    (h : inRange p t (half j)) :
    base j r + routed j (residue p t (half j)) (width j) =
      (if j then RInstr.j ((t : Int) - p) else RInstr.beq (5+r) 0 ((t : Int) - p)).encode := by
  cases j
  · exact (b_route _ r).trans (branch_fields p t r (hr rfl) h)
  · exact (j_route _).trans (jump_fields p t h)

/-- On a sign-consistent, in-range pair, exactly the reserved word is replaced. -/
theorem patch_run (j : Bool) (s : MSt) (sign : s.regs 5 = 0 ↔ s.regs 14 ≤ s.regs 15)
    (hr : j = false → s.regs 4 ≤ 26)
    (fit : fits (4 * ((s.regs 15 : Int) - s.regs 14)) (if j then 21 else 13) = true) :
    let t := brun (patchStmt j) s
    t.mem = upd s.mem (s.regs 14) ((if j then RInstr.j ((s.regs 15 : Int) - s.regs 14)
      else RInstr.beq (5+s.regs 4) 0 ((s.regs 15 : Int) - s.regs 14)).encode) ∧
    ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 16 → t.regs r = s.regs r := by
  have h := (range_iff j _ _).mpr fit
  obtain ⟨guard,rem,a,m,f⟩ := prepared j s sign
  have rem' := rem.trans (Nat.mod_eq_of_lt (residue_lt j _ _ h)).symm
  obtain ⟨word,mem,frame⟩ := scatter_run j _ _ _ _ rem'
  rw [a,routed_eq j _ _ _ hr h] at word
  have addr := (f.trans frame) 14 (by decide) (by decide) (by decide) (by decide)
  simp only [patchStmt,brun,guard.mpr h,↓reduceIte,acceptStmt,execB,mem,m,addr,word]
  exact ⟨trivial,f.trans frame⟩

/-- The range failure path clears the count and reports failure without any store. -/
theorem patch_reject (j : Bool) (s : MSt) (sign : s.regs 5 = 0 ↔ s.regs 14 ≤ s.regs 15)
    (fit : fits (4 * ((s.regs 15 : Int) - s.regs 14)) (if j then 21 else 13) = false) :
    let t := brun (patchStmt j) s
    t.mem = s.mem ∧ t.regs 12 = 1 ∧ t.regs 10 = 0 := by
  have guard := (prepared j s sign).1
  have nz : (brun (checkStmt j) s).regs 8 ≠ 0 := by
    rw [Ne,guard,range_iff,fit]; decide
  simp only [patchStmt,brun,nz,↓reduceIte,rejectStmt,execB]
  by_cases h : s.regs 5 = 0 <;> simp [checkStmt,brun,execB,upd,h]

-- Compare the two fixed-width generated statements, not their possible input states.
set_option maxRecDepth 8192 in
theorem patch_gen (j : Bool) (alloc : Nat) : Sys.gen ((branch% patch) j) alloc = patchStmt j := by
  cases j <;> cbv

/-- The actual Sys patch, including the unrolled scatter, executes to completion.
The displacement is measured in words and the signed range in bytes. The caller
supplies a sign consistent with the ordering of the two table entries. -/
theorem patch_exec (j : Bool) (s : MSt) (sign : s.regs 5 = 0 ↔ s.regs 14 ≤ s.regs 15)
    (hr : j = false → s.regs 4 ≤ 26) :
    let code := compile (Sys.gen ((branch% patch) j))
    let d := (s.regs 15 : Int) - s.regs 14
    ∃ t c, Steps code 0 s code.length t c ∧
      if fits (4*d) (if j then 21 else 13) then
        t.mem = upd s.mem (s.regs 14)
          (if j then RInstr.j d else RInstr.beq (5+s.regs 4) 0 d).encode ∧
        ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 16 → t.regs r = s.regs r
      else t.mem = s.mem ∧ t.regs 12 = 1 ∧ t.regs 10 = 0 := by
  dsimp only
  rw [patch_gen]
  refine ⟨_,_,compile_run (brun_eval _ (patch_branching j) s),?_⟩
  by_cases h : fits (4 * ((s.regs 15 : Int) - s.regs 14)) (if j then 21 else 13) = true
  · rw [ite_eq_left h]
    exact patch_run j s sign hr h
  · rw [ite_eq_right h]
    exact patch_reject j s sign (Bool.eq_false_iff.mpr h)

open SelfHost.Stage1 SafeLink NativeEncoding

/-- Both table lookups use the same mapped base, including on a later patch failure. -/
theorem readPair_ok (s : MSt) (base : 0x1200 ≤ s.regs 11)
    (src : s.regs 11 + s.regs 13 < Resource.memoryEnd)
    (dst : s.regs 11 + s.regs 15 < Resource.memoryEnd) : OK (Sys.gen readPair) s := by
  have high : Resource.memoryEnd < W := by decide
  exact ⟨⟨⟨Nat.lt_trans src high,Nat.le_trans base (Nat.le_add_right _ _),src⟩,
    Nat.lt_trans dst high⟩,Nat.le_trans base (Nat.le_add_right _ _),dst⟩

private theorem double_safe (n : Nat) (s : MSt) (h : s.regs 8 * 2^n < W) :
    OK (doubleStmt n) s ∧ lrun (doubleStmt n) s = srun (doubleStmt n) s := by
  induction n with
  | zero => simp [doubleStmt,Stmt.skip,OK,lrun,srun]
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    obtain ⟨ok,eq⟩ := ih (by omega)
    simp [doubleStmt,OK,lrun,srun,SafeAt,eq,ok,double_run,upd]
    omega

private theorem start_safe (j : Bool) (s : MSt) (hr : j = false → s.regs 4 ≤ 26) :
    let p := startStmt j (negStmt j)
    OK p s ∧ (lrun p s).regs 7 ≤ 2^31 ∧ (lrun p s).regs 14 = s.regs 14 := by
  have neg : OK (negStmt j) s ∧ (lrun (negStmt j) s).regs 4 = s.regs 4 ∧
      (lrun (negStmt j) s).regs 14 = s.regs 14 := by
    by_cases h : s.regs 5 = 0 <;> simp [negStmt,OK,SafeAt,lrun,Stmt.skip,execB,upd,h]
  cases j with
  | true => simp [startStmt,OK,lrun,execB,upd,SafeAt,neg.1,neg.2.2]
  | false =>
    have r := hr rfl
    let t := execB (.add 8 4 8) (execB (.li 8 5) (execB (.li 7 99) (lrun (negStmt false) s)))
    obtain ⟨ok,eq⟩ := double_safe 15 t (by simp [t,execB,upd,neg.2.1]; omega)
    unfold t at ok eq
    simp only [startStmt,Bool.false_eq_true,↓reduceIte,fieldStmt,OK,lrun,neg.1,ok,eq,double_run]
    simp [execB,SafeAt,upd,neg.2.1,neg.2.2]
    omega

private theorem scatter_room (a b n : Nat) (hw : b ≤ 2^31)
    (room : a + (n+1) * 2^31 < W) :
    (a + b < W ∧ a + b + n * 2^31 < W) ∧ a + n * 2^31 < W := by
  omega

-- Reserve one maximal bit weight per remaining scatter step. This works even
-- without a displacement invariant, regardless of which additions are taken.
private theorem scatter_safe (j : Bool) (n : Nat) (p : Stmt) (s : MSt)
    (hn : n ≤ width j) (ok : OK p s) (room : (lrun p s).regs 7 + n * 2^31 < W) :
    OK (tailStmt j n p) s ∧ (lrun (tailStmt j n p) s).regs 14 = (lrun p s).regs 14 := by
  induction n generalizing p with
  | zero => exact ⟨ok,rfl⟩
  | succ n ih =>
    have hw : weight j n ≤ 2^31 := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have bound : ∀ i : Fin (width j), (branch% position) j i.val ≤ 31 := by
        cases j <;> decide +kernel
      exact bound ⟨n,hn⟩
    obtain ⟨yes,no⟩ := scatter_room _ _ _ hw room
    have step : OK (stepStmt j n p) s ∧ (lrun (stepStmt j n p) s).regs 7 + n * 2^31 < W ∧
        (lrun (stepStmt j n p) s).regs 14 = (lrun p s).regs 14 := by
      by_cases h : 2^n - (lrun p s).regs 16 = 0 <;>
        simp [stepStmt,OK,lrun,SafeAt,Stmt.skip,execB,upd,h,ok] <;> assumption
    obtain ⟨safe,addr⟩ := ih _ (by omega) step.1 step.2.1
    exact ⟨safe,addr.trans step.2.2⟩

private theorem accept_safe (j : Bool) (s : MSt) (hr : j = false → s.regs 4 ≤ 26)
    (addr : 0x1200 ≤ s.regs 14 ∧ s.regs 14 < Resource.memoryEnd) : OK (acceptStmt j) s := by
  obtain ⟨ok,small,frame⟩ := start_safe j s hr
  have w : width j ≤ 19 := by cases j <;> decide
  obtain ⟨safe,eq⟩ := scatter_safe j (width j) _ s (Nat.le_refl _) ok (by omega)
  rw [acceptStmt,OK,OK,SafeAt,eq,frame]
  exact ⟨safe,addr⟩

/-- The actual patch checks, scatter and store are safe on both the accepted
and rejected paths. No assumptions about the sign or target are needed. -/
theorem patch_ok (j : Bool) (s : MSt) (hr : j = false → s.regs 4 ≤ 26)
    (addr : 0x1200 ≤ s.regs 14 ∧ s.regs 14 < Resource.memoryEnd) : SafeLink.OK (patchStmt j) s := by
  have check : OK (checkStmt j) s ∧ (lrun (checkStmt j) s).regs 4 = s.regs 4 ∧
      (lrun (checkStmt j) s).regs 14 = s.regs 14 := by
    by_cases h : s.regs 5 = 0 <;> simp [checkStmt,OK,SafeAt,lrun,execB,upd,h]
  rw [patchStmt,OK,OK]
  refine ⟨check.1,?_⟩
  split
  · exact accept_safe j _ (by rwa [check.2.1]) (by rwa [check.2.2])
  · simp [rejectStmt,OK,SafeAt]

theorem patch_safe (j : Bool) (s : MSt) (hr : j = false → s.regs 4 ≤ 26)
    (addr : 0x1200 ≤ s.regs 14 ∧ s.regs 14 < Resource.memoryEnd) :
    SafeLink.Run (patchStmt j) s (brun (patchStmt j) s) := by
  have lf : LoopFree (patchStmt j) = true := by cases j <;> decide +kernel
  have eq : ∀ p t, brun p t = lrun p t := by
    intro p
    induction p <;> intro t <;> simp_all only [brun,lrun]
  rw [eq]
  exact Run.lf lf (patch_ok j s hr addr)

end FormLang.Stage2.NativeBranch
