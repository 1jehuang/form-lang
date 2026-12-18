import FormLang.Sys.Tlb

/-!
# Two-level page tables and `switchRoot` under the `Sys` ISA

`Sys/Tlb` fixes a one-level table at a constant base. Here the table is
**two-level** and its root lives in a machine register (`rootReg`, the
analogue of `satp`/`cr3`), so switching address spaces is ordinary ISA code:
a register write followed by a fence.

* `walk m v`: root `regs rootReg`; level 1 entry `mem (root + v / F)` is the
  base of a leaf table; leaf entry `mem (l1 + v % F)` is the physical word.
  A TLB miss costs two loads.
* `Safe b m`: `b` leaves every translation unchanged. `safe_li`.., `safe_st`
  give syntactic sufficient conditions (no write to `rootReg`; store outside
  the table footprint). Writing `rootReg` is exactly what `switchRoot` does.
* `agree_step`, `coh_step`, `coh_fence`, `fenced_sound`: with a coherent TLB
  the machine equals the always-walk reference; coherence survives safe steps;
  if every unsafe step is immediately fenced the whole program is exact.
* `switchRoot`: `rootReg := regs k; fence`. `switch_sound`: from any coherent
  state it ends coherent with the new root and has exact cost.
* `tlb_persists`, `switch_stale`: without the fence a cached translation of
  the old address space survives the switch, so loads read the previous
  process's memory. `leak_witness` / `isolated_witness`: concrete two-process
  programs, the unfenced one reads process A's secret from process B.
-/

set_option linter.deprecated false

namespace FormLang.Sys.PageTable
open Isa Mmio
abbrev TSt := Tlb.TSt

/-- Register holding the page-table root, distinct from scratch register 16. -/
abbrev rootReg : Nat := 15
/-- Fan-out of each table level. -/
abbrev F : Nat := 16

/-- Two-level walk with the root taken from `rootReg`. -/
def walk (m : MSt) (v : Nat) : Nat := m.mem (m.mem (m.regs rootReg + v / F) + v % F)

/-- Translate: hit is free, miss walks (two loads) and fills. -/
def xl (t : TSt) (v : Nat) : Nat × (Nat → Option Nat) × Cost Res :=
  match t.tlb v with
  | some pa => (pa, t.tlb, 0)
  | none => (walk t.m v, fun u => if u = v then some (walk t.m v) else t.tlb u, mk 0 2 0 0)

def execT : Basic → TSt → TSt × Cost Res
  | .ld rd ra, t =>
    let (pa, tl, c) := xl t (t.m.regs ra)
    (⟨{ t.m with regs := upd t.m.regs rd (t.m.mem pa) }, tl⟩, bcost (.ld rd ra) + c)
  | .st ra rs, t =>
    let (pa, tl, c) := xl t (t.m.regs ra)
    (⟨{ t.m with mem := upd t.m.mem pa (t.m.regs rs) }, tl⟩, bcost (.st ra rs) + c)
  | .ldw k rd ra, t =>
    let x := t.m.regs ra
    let (pa, tl, c) := xl t (x / 8)
    (⟨{ t.m with regs := upd t.m.regs rd (getB (t.m.mem pa) (x % 8) k.bytes) }, tl⟩,
      bcost (.ldw k rd ra) + c)
  | .stw k ra rs, t =>
    let x := t.m.regs ra
    let (pa, tl, c) := xl t (x / 8)
    (⟨{ t.m with mem := upd t.m.mem pa (putB (t.m.mem pa) (x % 8) k.bytes (t.m.regs rs)) }, tl⟩,
      bcost (.stw k ra rs) + c)
  | .fence, t => (⟨t.m, fun _ => none⟩, bcost .fence)
  | b, t => (⟨execB b t.m, t.tlb⟩, bcost b)

/-- Architectural reference: every access walks. -/
def execR : Basic → MSt → MSt
  | .ld rd ra, m => { m with regs := upd m.regs rd (m.mem (walk m (m.regs ra))) }
  | .st ra rs, m => { m with mem := upd m.mem (walk m (m.regs ra)) (m.regs rs) }
  | .ldw k rd ra, m =>
    let pa := walk m (m.regs ra / 8)
    { m with regs := upd m.regs rd (getB (m.mem pa) (m.regs ra % 8) k.bytes) }
  | .stw k ra rs, m =>
    let pa := walk m (m.regs ra / 8)
    { m with mem := upd m.mem pa (putB (m.mem pa) (m.regs ra % 8) k.bytes (m.regs rs)) }
  | b, m => execB b m

def runT : List Basic → TSt → TSt × Cost Res
  | [], t => (t, 0)
  | b :: bs, t => let (t1, c1) := execT b t; let (t2, c2) := runT bs t1; (t2, c1 + c2)

def runR : List Basic → MSt → MSt
  | [], m => m
  | b :: bs, m => runR bs (execR b m)

/-- Every cached translation is what the current tables (and root) say. -/
def Coh (t : TSt) : Prop := ∀ v pa, t.tlb v = some pa → walk t.m v = pa

/-- `b` changes no translation. -/
def Safe (b : Basic) (m : MSt) : Prop := ∀ v, walk (execR b m) v = walk m v

theorem xl_coh {t : TSt} (h : Coh t) (v : Nat) : (xl t v).1 = walk t.m v := by
  unfold xl; split
  · next pa hp => exact (h v pa hp).symm
  · rfl

theorem agree_step {t : TSt} (h : Coh t) (b : Basic) : (execT b t).1.m = execR b t.m := by
  cases b <;> simp only [execT, execR] <;> first | rw [xl_coh h] | rfl

theorem coh_fill {t : TSt} (h : Coh t) (v : Nat) :
    ∀ u pa, (xl t v).2.1 u = some pa → walk t.m u = pa := by
  unfold xl; split
  · exact h
  · intro u pa hu; simp only at hu; split at hu
    · subst_vars; cases hu; rfl
    · exact h u pa hu

/-- Entries of the stepped TLB are correct for the *old* memory. -/
theorem tlb_step {t : TSt} (h : Coh t) (b : Basic) :
    ∀ u pa, (execT b t).1.tlb u = some pa → walk t.m u = pa := by
  cases b with
  | ld rd ra => exact coh_fill h _
  | st ra rs => exact coh_fill h _
  | ldw => exact coh_fill h _
  | stw => exact coh_fill h _
  | fence => intro u pa hu; simp [execT] at hu
  | li => exact h
  | add => exact h
  | sub => exact h

/-- **Coherence survives every safe step.** -/
theorem coh_step {t : TSt} (h : Coh t) (b : Basic) (hb : Safe b t.m) : Coh (execT b t).1 := by
  intro u pa hu
  rw [agree_step h b, hb u]; exact tlb_step h b u pa hu

theorem coh_fence (t : TSt) : Coh (execT .fence t).1 := by
  intro u pa h; simp [execT] at h

/-! ## Syntactic safety -/

theorem safe_fence (m : MSt) : Safe .fence m := fun _ => rfl

private theorem walk_regs {m m' : MSt} (hm : m'.mem = m.mem)
    (hr : m'.regs rootReg = m.regs rootReg) (v : Nat) : walk m' v = walk m v := by
  simp only [walk, hm, hr]

/-- Register writes other than to `rootReg` are safe. -/
theorem safe_li {rd n : Nat} (h : rd ≠ rootReg) (m : MSt) : Safe (.li rd n) m :=
  walk_regs rfl (by simp [execR, execB, upd, Ne.symm h])
theorem safe_add {rd a b : Nat} (h : rd ≠ rootReg) (m : MSt) : Safe (.add rd a b) m :=
  walk_regs rfl (by simp [execR, execB, upd, Ne.symm h])
theorem safe_sub {rd a b : Nat} (h : rd ≠ rootReg) (m : MSt) : Safe (.sub rd a b) m :=
  walk_regs rfl (by simp [execR, execB, upd, Ne.symm h])
theorem safe_ld {rd ra : Nat} (h : rd ≠ rootReg) (m : MSt) : Safe (.ld rd ra) m :=
  walk_regs rfl (by simp [execR, upd, Ne.symm h])

/-- Physical words the walk may read: level-1 entries and leaf entries. -/
def InPT (m : MSt) (a : Nat) : Prop :=
  ∃ v, a = m.regs rootReg + v / F ∨ a = m.mem (m.regs rootReg + v / F) + v % F

/-- A store whose physical target is outside the table footprint is safe. -/
theorem safe_st {ra rs : Nat} (m : MSt) (h : ¬ InPT m (walk m (m.regs ra))) :
    Safe (.st ra rs) m := by
  intro v
  have h1 : walk m (m.regs ra) ≠ m.regs rootReg + v / F := fun e => h ⟨v, .inl e⟩
  have h2 : walk m (m.regs ra) ≠ m.mem (m.regs rootReg + v / F) + v % F :=
    fun e => h ⟨v, .inr e⟩
  simp only [walk, execR] at h1 h2 ⊢
  simp only [upd, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]

/-! ## Fence discipline -/

/-- Every unsafe instruction is immediately followed by a fence. -/
def FencedOK : List Basic → MSt → Prop
  | [], _ => True
  | [b], m => Safe b m
  | b :: c :: bs, m =>
    (Safe b m ∧ FencedOK (c :: bs) (execR b m)) ∨ (c = .fence ∧ FencedOK bs (execR b m))

/-- **Fence sufficiency.** From a coherent state a fenced program computes the
reference result and ends coherent. -/
theorem fenced_sound : ∀ (bs : List Basic) (t : TSt), Coh t →
    FencedOK bs t.m → (runT bs t).1.m = runR bs t.m ∧ Coh (runT bs t).1
  | [], t, h, _ => ⟨rfl, h⟩
  | [b], t, h, hf => by
    simp only [FencedOK] at hf
    simp only [runT, runR]
    exact ⟨agree_step h b, coh_step h b hf⟩
  | b :: c :: bs, t, h, hf => by
    simp only [FencedOK] at hf
    rcases hf with ⟨hs, hf⟩ | ⟨rfl, hf⟩
    · have ih := fenced_sound (c :: bs) _ (coh_step h b hs) (by rw [agree_step h b]; exact hf)
      simp only [runT, runR] at ih ⊢; rw [← agree_step h b]; exact ih
    · have e1 := agree_step h b
      have hc := coh_fence (execT b t).1
      have e2 : (execT .fence (execT b t).1).1.m = execR .fence (execR b t.m) := by
        simp only [execT, execR, execB]; exact e1
      have ih := fenced_sound bs _ hc (by rw [e2]; exact hf)
      simp only [runT, runR]; rw [← e2]; exact ih

theorem runT_append (as bs : List Basic) (t : TSt) :
    (runT (as ++ bs) t).1 = (runT bs (runT as t).1).1 := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, runT]; exact ih _

theorem runT_cost_append (as bs : List Basic) (t : TSt) :
    (runT (as ++ bs) t).2 = (runT as t).2 + (runT bs (runT as t).1).2 := by
  induction as generalizing t with
  | nil => simp [runT, Cost.zero_add]
  | cons a as ih => simp only [List.cons_append, runT]; rw [ih, Cost.add_assoc]

theorem runR_append (as bs : List Basic) (m : MSt) :
    runR (as ++ bs) m = runR bs (runR as m) := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, runR]; exact ih _

/-! ## Switching address spaces -/

/-- Copy register `k` to `rootReg` using r16 as scratch, then flush the TLB. -/
def switchRoot (k : Nat) : Stmt :=
  .seq (.seq (.basic (.li 16 0)) (.basic (.add rootReg k 16))) (.basic .fence)

/-- The same with an immediate root. -/
def switchRootImm (n : Nat) : Stmt :=
  .seq (.basic (.li rootReg n)) (.basic .fence)

theorem switchRoot_code (k : Nat) :
    basics (switchRoot k) = [.li 16 0, .add rootReg k 16, .fence] := rfl

/-- **`switchRoot` is sound.** From any coherent state (and reading the new
root from register `k ≠ 16`), the TLB machine ends coherent, agrees with the
reference, has `rootReg` set to the new root, and costs exactly three
instructions and one flush. -/
theorem switch_sound (k : Nat) (hk : k ≠ 16) (t : TSt) (h : Coh t) :
    let r := runT (basics (switchRoot k)) t
    Coh r.1 ∧ r.1.m = runR (basics (switchRoot k)) t.m ∧
      r.1.m.regs rootReg = t.m.regs k ∧ r.2 = mk 3 0 0 0 1 := by
  rw [switchRoot_code]
  have hf : FencedOK [.li 16 0, .add rootReg k 16, .fence] t.m :=
    .inl ⟨safe_li (by decide) _, .inr ⟨rfl, trivial⟩⟩
  obtain ⟨e, hc⟩ := fenced_sound _ t h hf
  refine ⟨hc, e, ?_, ?_⟩
  · rw [e]; simp [runR, execR, execB, upd, hk]
  · apply cost_ext <;> rfl

/-! ## Necessity: no fence, the old address space leaks -/

theorem xl_keep {t : TSt} {v pa : Nat} (h : t.tlb v = some pa) (w : Nat) :
    (xl t w).2.1 v = some pa := by
  unfold xl; split
  · exact h
  · simp only; split
    · next e => subst e; simp_all
    · exact h

/-- A cached translation survives every fence-free program, including writes
to `rootReg`. -/
theorem tlb_persists {v pa : Nat} : ∀ (bs : List Basic) (t : TSt),
    Tlb.fenceFree bs = true → t.tlb v = some pa → (runT bs t).1.tlb v = some pa
  | [], _, _, h => h
  | b :: bs, t, hf, h => by
    cases b with
    | fence => simp [Tlb.fenceFree] at hf
    | ld rd ra => exact tlb_persists bs _ hf (xl_keep h _)
    | st ra rs => exact tlb_persists bs _ hf (xl_keep h _)
    | ldw => exact tlb_persists bs _ hf (xl_keep h _)
    | stw => exact tlb_persists bs _ hf (xl_keep h _)
    | li => exact tlb_persists bs _ hf h
    | add => exact tlb_persists bs _ hf h
    | sub => exact tlb_persists bs _ hf h

/-- **Stale after an unfenced switch.** If `v ↦ pa` was cached under the old
root, then after setting `rootReg` with no fence (and any further fence-free
code) a load through `v` reads physical `pa` of the *old* address space. -/
theorem switch_stale (n : Nat) (bs : List Basic) (t : TSt) {v pa rd ra : Nat}
    (hf : Tlb.fenceFree bs = true) (hv : t.tlb v = some pa)
    (hr : (runT (.li rootReg n :: bs) t).1.m.regs ra = v) :
    (runT (.li rootReg n :: bs ++ [.ld rd ra]) t).1.m.regs rd =
      (runT (.li rootReg n :: bs) t).1.m.mem pa := by
  rw [runT_append]
  have hp := tlb_persists (.li rootReg n :: bs) t (by simpa [Tlb.fenceFree] using hf) hv
  generalize (runT (.li rootReg n :: bs) t).1 = t' at hr hp ⊢
  subst hr
  simp only [runT, execT, xl, hp, upd, if_pos]

/-! ## Two processes -/

/-- Process A: root 1000, l1[0] = 1100, leaf[0] = 500 holding secret 42.
Process B: root 2000, l1[0] = 2100, leaf[0] = 600 holding 7. A is running and
has cached `0 ↦ 500`. -/
def st2 : TSt :=
  ⟨⟨fun r => if r = rootReg then 1000 else 0, fun a =>
      if a = 1000 then 1100 else if a = 1100 then 500 else if a = 500 then 42 else
      if a = 2000 then 2100 else if a = 2100 then 600 else if a = 600 then 7 else 0⟩,
   fun u => if u = 0 then some 500 else none⟩

theorem st2_coh : Coh st2 := by
  intro u pa h; simp only [st2] at h; split at h
  · cases h; subst_vars; rfl
  · cases h

/-- B's code: switch to root 2000, then load virtual word 0. -/
def procB (fenced : Bool) : Stmt :=
  let setRoot := if fenced then switchRootImm 2000 else .basic (.li rootReg 2000)
  .seq (.seq setRoot (.basic (.li 16 0))) (.basic (.ld 17 16))

/-- **Leak.** Without the fence, B reads A's secret 42; the architecture says 7. -/
theorem leak_witness :
    (runT (basics (procB false)) st2).1.m.regs 17 = 42 ∧
    (runR (basics (procB false)) st2.m).regs 17 = 7 := by
  constructor <;> rfl

/-- **Isolation.** With `switchRoot`, B reads its own word 7. -/
theorem isolated_witness :
    (runT (basics (procB true)) st2).1.m.regs 17 = 7 ∧
    (runR (basics (procB true)) st2.m).regs 17 = 7 := by
  constructor <;> rfl

/-- Isolation holds for B's program in general by `fenced_sound`, not just by
evaluation. -/
theorem isolated_general :
    (runT (basics (procB true)) st2).1.m = runR (basics (procB true)) st2.m := by
  have e : basics (procB true) = [.li rootReg 2000, .fence, .li 16 0, .ld 17 16] := rfl
  rw [e]
  refine (fenced_sound _ st2 st2_coh ?_).1
  simp only [FencedOK]
  exact Or.inr ⟨trivial, Or.inl ⟨safe_li (by decide) _, safe_ld (by decide) _⟩⟩

/-- **Exact cost** of the fenced switch plus first access: four instructions,
one data load plus a two-load walk (the flush made it miss), one flush. -/
theorem isolated_cost : (runT (basics (procB true)) st2).2 = mk 4 3 0 0 1 := by
  apply cost_ext <;> rfl

end FormLang.Sys.PageTable
