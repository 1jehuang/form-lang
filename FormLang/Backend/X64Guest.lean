import FormLang.Sys.KAccess
import FormLang.Backend.X64Proof

/-! The compiled metered guest body, stopping at (not executing) `ret`.
No wrapper, byte decoder, concurrency or hardware timing assumptions are modeled here. -/
namespace FormLang.Backend.X64
open Isa Sys KInvoke

/-- Safety of every reachable instruction, including prefixes of rejected runs. -/
def GSafe (E : Env) (s : MSt) : Prop :=
  ∀ {pc t c i}, Steps guestCode 0 s pc t c → fetch guestCode pc = some i → Safe E i t

-- Only the branch falling through pc 26 increments the accumulator. The cursor
-- increment at pc 8 inherits its bound from the preceding direct-map load.
private def Inv (pc : Int) (s : MSt) : Prop :=
  s.regs 0 < 256 ∧ (pc ≠ 0 → s.regs 16 = 1) ∧ (pc ≥ 2 → s.regs 17 = 255) ∧
  (pc = 4 → s.regs 5 = 0) ∧ (pc = 8 → s.regs 1 + 1 < W) ∧
  (pc = 26 → s.regs 19 = 255 - s.regs 5) ∧ (pc = 27 → s.regs 5 < 255)

private def Local (pc : Int) (i : Instr) : Prop :=
  ∀ E s, Inv pc s → (∀ j, KAccess.Reads s i j → Win E j) →
    Safe E i s ∧ Inv (stepI i pc s).1 (stepI i pc s).2.1

private def Check (k : Nat) : List Instr → Prop
  | [] => True
  | i :: is => Local k i ∧ Check (k+1) is

private theorem lookup {C : List Instr} {i : Instr} {k j : Nat}
    (h : Check k C) (f : C[j]? = some i) : Local (↑(k+j)) i := by
  induction C generalizing k j with
  | nil => simp at f
  | cons a l ih =>
    cases j with
    | zero => simp at f; subst i; exact h.1
    | succ j =>
      rw [show k + j.succ = k+1+j by omega]
      exact ih h.2 (by simpa using f)

-- Check the 36 static instruction sites once (including both branch successors).
-- This finite check depends on the emitted layout, not on request size or fuel.
set_option maxHeartbeats 1000000 in
private theorem checked : Check 0 guestCode := by
  conv => arg 2; cbv
  repeat' first | exact True.intro | apply And.intro
  all_goals
    intro E s h r
    simp only [stepI]
    try split
    all_goals simp [Inv, Safe, KAccess.Reads, execB, upd] at h r ⊢
    all_goals try exact h
    all_goals try unfold Win at r ⊢
    all_goals grind only

private theorem local_step {E : Env} {s t : MSt} {pc c i}
    (span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win E (s.regs 1+j))
    (path : Steps guestCode 0 s pc t c) (hf : fetch guestCode pc = some i) (inv : Inv pc t) :
    Safe E i t ∧ Inv (stepI i pc t).1 (stepI i pc t).2.1 := by
  obtain ⟨hn,_,f⟩ := fetch_some hf
  have h : Local pc i := by simpa [Int.toNat_of_nonneg hn] using lookup checked f
  apply h E t inv
  intro j read
  obtain ⟨rfl,lt⟩ := (KAccess.guest_prefix path hf j).1 read
  exact span _ lt

private theorem advance {E : Env} {s t u : MSt} {pc pc' c d}
    (span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win E (s.regs 1+j))
    (path : Steps guestCode 0 s pc t c) (inv : Inv pc t)
    (tail : Steps guestCode pc t pc' u d) : Inv pc' u := by
  induction tail generalizing c with
  | refl => exact inv
  | step hf he _ ih =>
    have nextInv := (local_step span path hf inv).2
    rw [he] at nextInv
    exact ih (path.trans (.step hf he .refl)) nextInv

/-- No extra one-past bound: the scaled address at the load already suffices. -/
theorem guest_safe {E : Env} {s : MSt} (byte : s.regs 0 < 256)
    (span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win E (s.regs 1+j)) : GSafe E s := by
  intro pc t c i path hf
  exact (local_step span path hf (advance span .refl (by simp [Inv, byte]) path)).1

private theorem liftPath {E : Env} {s t u : MSt} {pc pc' c d}
    (safe : GSafe E s) (path : Steps guestCode 0 s pc t c)
    (tail : Steps guestCode pc t pc' u d) : ∃ n, SRun guestCode E pc t pc' u d n := by
  induction tail generalizing c with
  | refl => exact ⟨0, .refl⟩
  | step hf he _ ih =>
    obtain ⟨n, run⟩ := ih (path.trans (.step hf he .refl))
    exact ⟨_, .step hf he (safe path hf) run⟩

/-- Reusable before establishing a machine representation, for any continuation. -/
theorem guest_srun {E : Env} {s : MSt} (byte : s.regs 0 < 256)
    (span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win E (s.regs 1+j)) :
    ∃ t c n, SRun guestCode E 0 s guestCode.length t c n ∧ KGuest.Contract s t c := by
  obtain ⟨t,c,path,post⟩ := KGuest.guest_isa s byte
  obtain ⟨n,run⟩ := liftPath (guest_safe byte span) .refl path
  exact ⟨t,c,n,run,post⟩

/-- The lowered list is concrete, not a successful compilation hypothesis. -/
def guestProgram : List XInstr := (lowerA guestCode).toOption.getD []

theorem guest_lower : lowerA guestCode = .ok guestProgram := by rfl

/-- Arbitrary gas, length and words. Retain the safe run as a witness for the
exact retired count and for simulation under a different continuation. -/
theorem guest_compile_correct {E : Env} {s : MSt} {x : XSt} (rel : Rel E s x)
    (byte : s.regs 0 < 256)
    (span : ∀ j, j < min (s.regs 2) (s.regs 3) → Win E (s.regs 1+j)) :
    ∃ t c n y, SRun guestCode E 0 s guestCode.length t c n ∧ KGuest.Contract s t c ∧
      XSteps guestProgram 0 x (start guestCode guestCode.length) y n ∧ Rel E t y ∧
      fetchX guestProgram (start guestCode guestCode.length) = some .ret := by
  obtain ⟨t,c,n,run,post⟩ := guest_srun byte span
  obtain ⟨_,y,steps,rep,stop⟩ := compile_correct guest_lower run rel
  exact ⟨t,c,n,y,run,post,steps,rep,stop⟩

theorem guest_retired {E : Env} {a b : Int} {s t : MSt} {c n}
    (run : SRun guestCode E a s b t c n) : n ≤ 5 * c.get .instr := by
  induction run with
  | refl => simp
  | @step pc s i pc' s' d _ _ _ _ hf he _ _ ih =>
    have sizes : guestCode.all (fun i => decide (xLen i ≤ 5)) = true := by decide
    have small : xLen i ≤ 5 := of_decide_eq_true
      (List.all_eq_true.mp sizes i (List.mem_of_getElem? (fetch_some hf).2.2))
    have one : d.get .instr = 1 := by
      have eq := congrArg (fun z => z.2.2.get Res.instr) he
      rw [← show (stepI i pc s).2.2.get .instr = d.get .instr from eq]
      cases i with
      | basic b => cases b <;> rfl
      | _ => rfl
    rw [Cost.add_get, one]; omega

open KService

/-- For an actual loaded request, expose both machine result registers and the
service receipt. Only the loaded words need to be in the direct-map window. -/
theorem guest_loaded {q : Request} {p : Nat} {s : MSt} {E : Env} {x : XSt}
    (loaded : Loaded q p s) (span : ∀ j, j < q.code.length → Win E (p+j)) (rel : Rel E s x) :
    ∃ t c n y, SRun guestCode E 0 s guestCode.length t c n ∧ KGuest.Contract s t c ∧
      XSteps guestProgram 0 x (start guestCode guestCode.length) y n ∧ Rel E t y ∧
      fetchX guestProgram (start guestCode guestCode.length) = some .ret ∧
      y.r 8 = t.regs 4 ∧ y.r 9 = t.regs 5 ∧
      receipt t = (engine q.input q.code).elim .invalid Response.result ∧
      (∀ a, Win E a → y.m.mem (E.gp + 8*a - X86.KBASE) = x.m.mem (E.gp + 8*a - X86.KBASE)) ∧
      n ≤ 95 * q.code.length + 60 := by
  obtain ⟨t,c,n,y,run,post,steps,rep,stop⟩ := guest_compile_correct rel
    (by rw [loaded.arg]; exact q.input.toNat_lt)
    (by simpa only [loaded.base, loaded.len, loaded.gas, Nat.min_self] using span)
  -- Reuse the request-level receipt proof. Determinism identifies its ISA
  -- execution with ours. No reset is part of the XSteps witness.
  obtain ⟨u,_,d,_,pair⟩ := terminates loaded
  obtain ⟨answer,_,limit,_⟩ := contract loaded pair
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run.toSteps pair.eval
  refine ⟨t,c,n,y,run,post,steps,rep,stop,rep.reg 4 8 rfl,rep.reg 5 9 rfl,answer,?_,?_⟩
  · intro a ha
    rw [rep.mem a ha, rel.mem a ha, post.memory]
  · have := guest_retired run
    omega


theorem ret_det {P : List XInstr} {a b : Int} {x y z : XSt} {n m : Nat}
    (stop : fetchX P b = some .ret) (h : XSteps P a x b y n) (g : XSteps P a x b z m) :
    y = z ∧ n = m := by
  induction h generalizing m with
  | refl =>
    cases g with
    | refl => exact ⟨rfl,rfl⟩
    | step hf hn _ => rw [stop] at hf; cases hf; cases hn
  | step hf hn _ ih =>
    cases g with
    | refl => rw [stop] at hf; cases hf; cases hn
    | step hf' hn' tail =>
      rw [hf] at hf'; cases hf'
      rw [hn] at hn'; cases hn'
      obtain ⟨rfl,rfl⟩ := ih stop tail
      exact ⟨rfl,rfl⟩

/-- Conversely, every machine execution to the body exit has the engine's
receipt, with the very same retired count as its safe ISA witness. -/
theorem guest_refines {q : Request} {p : Nat} {s : MSt} {E : Env} {x y : XSt} {n : Nat}
    (loaded : Loaded q p s) (span : ∀ j, j < q.code.length → Win E (p+j)) (rel : Rel E s x)
    (steps : XSteps guestProgram 0 x (start guestCode guestCode.length) y n) :
    (if y.r 8 = 1 then Response.result (UInt8.ofNat (y.r 9)) else .invalid) =
      (engine q.input q.code).elim .invalid Response.result ∧
    n ≤ 95 * q.code.length + 60 ∧
    ∃ t c, SRun guestCode E 0 s guestCode.length t c n ∧ KGuest.Contract s t c ∧ Rel E t y := by
  obtain ⟨t,c,m,z,run,post,path,rep,stop,ok,value,answer,_,bound⟩ := guest_loaded loaded span rel
  obtain ⟨rfl,rfl⟩ := ret_det stop steps path
  exact ⟨by rw [ok,value]; exact answer, bound, t,c,run,post,rep⟩

end FormLang.Backend.X64
