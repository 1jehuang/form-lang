import FormLang.Sys.Mmio

/-!
# A TLB under the `Sys` ISA, and why the fence is necessary

The base ISA (`Isa.execB`) addresses memory physically. Here the same `Basic`
instructions run on a machine with **virtual addresses**, a one-level page
table at `ptb` (virtual word `v` maps to physical word `mem (ptb + v)`), and a
**TLB** caching translations.

* `execR`: the architectural reference. Every access walks the page table.
* `execT`: the real machine. A TLB hit is free, a miss walks (one extra load)
  and fills the entry. `fence` (`sfence.vma`) empties the TLB.
* `agree_step`: with a coherent TLB the machine does exactly what the reference
  does. `coh_step`: coherence survives every instruction except a store into
  the page table; `coh_fence`: the fence restores it.
* `fenced_sound`: **sufficiency.** If every page-table store is immediately
  followed by a fence, the TLB machine computes exactly the reference result.
* `tlb_persists`, `fence_necessary`: **necessity.** Without a fence, a cached
  translation survives any code at all, so after a remap every later access
  through the old mapping hits the stale physical word. `stale_witness` is a
  concrete program where the result is wrong.
* `fenced_witness`, `fenced_cost`: the fenced remap is correct, with exact
  cost on the TLB machine (page walks counted as loads).
-/

set_option linter.deprecated false

namespace FormLang.Sys.Tlb
open Isa Mmio

/-- Machine state with a TLB: virtual page `v` ↦ cached physical word. -/
structure TSt where
  m : MSt
  tlb : Nat → Option Nat

/-- Page-table walk. -/
def walk (ptb : Nat) (m : MSt) (v : Nat) : Nat := m.mem (ptb + v)

/-- Translate through the TLB: physical address, new TLB, extra cost. -/
def xl (ptb : Nat) (t : TSt) (v : Nat) : Nat × (Nat → Option Nat) × Cost Res :=
  match t.tlb v with
  | some pa => (pa, t.tlb, 0)
  | none => (walk ptb t.m v, fun u => if u = v then some (walk ptb t.m v) else t.tlb u, mk 0 1 0 0)

/-- The real machine: one instruction with the TLB. -/
def execT (ptb : Nat) : Basic → TSt → TSt × Cost Res
  | .ld rd ra, t =>
    let (pa, tl, c) := xl ptb t (t.m.regs ra)
    (⟨{ t.m with regs := upd t.m.regs rd (t.m.mem pa) }, tl⟩, bcost (.ld rd ra) + c)
  | .st ra rs, t =>
    let (pa, tl, c) := xl ptb t (t.m.regs ra)
    (⟨{ t.m with mem := upd t.m.mem pa (t.m.regs rs) }, tl⟩, bcost (.st ra rs) + c)
  | .ldw k rd ra, t =>
    let x := t.m.regs ra
    let (pa, tl, c) := xl ptb t (x / 8)
    (⟨{ t.m with regs := upd t.m.regs rd (getB (t.m.mem pa) (x % 8) k.bytes) }, tl⟩,
      bcost (.ldw k rd ra) + c)
  | .stw k ra rs, t =>
    let x := t.m.regs ra
    let (pa, tl, c) := xl ptb t (x / 8)
    (⟨{ t.m with mem := upd t.m.mem pa (putB (t.m.mem pa) (x % 8) k.bytes (t.m.regs rs)) }, tl⟩,
      bcost (.stw k ra rs) + c)
  | .fence, t => (⟨t.m, fun _ => none⟩, bcost .fence)
  | b, t => (⟨execB b t.m, t.tlb⟩, bcost b)

/-- The architectural reference: every access walks the current page table. -/
def execR (ptb : Nat) : Basic → MSt → MSt
  | .ld rd ra, m => { m with regs := upd m.regs rd (m.mem (walk ptb m (m.regs ra))) }
  | .st ra rs, m => { m with mem := upd m.mem (walk ptb m (m.regs ra)) (m.regs rs) }
  | .ldw k rd ra, m =>
    let pa := walk ptb m (m.regs ra / 8)
    { m with regs := upd m.regs rd (getB (m.mem pa) (m.regs ra % 8) k.bytes) }
  | .stw k ra rs, m =>
    let pa := walk ptb m (m.regs ra / 8)
    { m with mem := upd m.mem pa (putB (m.mem pa) (m.regs ra % 8) k.bytes (m.regs rs)) }
  | b, m => execB b m

def runT (ptb : Nat) : List Basic → TSt → TSt × Cost Res
  | [], t => (t, 0)
  | b :: bs, t => let (t1, c1) := execT ptb b t; let (t2, c2) := runT ptb bs t1; (t2, c1 + c2)

def runR (ptb : Nat) : List Basic → MSt → MSt
  | [], m => m
  | b :: bs, m => runR ptb bs (execR ptb b m)

/-- The TLB agrees with the page table. -/
def Coh (ptb : Nat) (t : TSt) : Prop := ∀ v pa, t.tlb v = some pa → walk ptb t.m v = pa

/-- A store whose (architectural) target lies in the page table `[ptb, ∞)`. -/
def ptStore (ptb : Nat) : Basic → MSt → Bool
  | .st ra _, m => decide (ptb ≤ walk ptb m (m.regs ra))
  | .stw _ ra _, m => decide (ptb ≤ walk ptb m (m.regs ra / 8))
  | _, _ => false

theorem xl_coh {ptb : Nat} {t : TSt} (h : Coh ptb t) (v : Nat) : (xl ptb t v).1 = walk ptb t.m v := by
  unfold xl; split
  · next pa hp => exact (h v pa hp).symm
  · rfl

/-- **Agreement.** With a coherent TLB, one machine step is the reference step. -/
theorem agree_step {ptb : Nat} {t : TSt} (h : Coh ptb t) (b : Basic) :
    (execT ptb b t).1.m = execR ptb b t.m := by
  cases b <;> simp only [execT, execR] <;> first | rw [xl_coh h] | rfl

theorem coh_fill {ptb : Nat} {t : TSt} (h : Coh ptb t) (v : Nat) :
    ∀ u pa, (xl ptb t v).2.1 u = some pa → walk ptb t.m u = pa := by
  unfold xl; split
  · exact h
  · intro u pa hu; simp only at hu; split at hu
    · subst_vars; cases hu; rfl
    · exact h u pa hu

/-- **Coherence is preserved** by every step except a page-table store. -/
theorem coh_step {ptb : Nat} {t : TSt} (h : Coh ptb t) (b : Basic) (hb : ptStore ptb b t.m = false) :
    Coh ptb (execT ptb b t).1 := by
  cases b with
  | ld rd ra => intro u pa hu; exact coh_fill h _ u pa hu
  | st ra rs =>
    intro u pa hu
    have hf := coh_fill h _ u pa hu
    simp only [ptStore, decide_eq_false_iff_not] at hb
    simp only [execT, walk] at hf ⊢
    rw [xl_coh h]; unfold upd; split
    · next he => exact absurd (he ▸ Nat.le_add_right ptb u) hb
    · exact hf
  | fence => intro u pa hu; simp [execT] at hu
  | ldw k rd ra => intro u pa hu; exact coh_fill h _ u pa hu
  | stw k ra rs =>
    intro u pa hu
    have hf := coh_fill h _ u pa hu
    simp only [ptStore, decide_eq_false_iff_not] at hb
    simp only [execT, walk] at hf ⊢
    rw [xl_coh h]; unfold upd; split
    · next he => exact absurd (he ▸ Nat.le_add_right ptb u) hb
    · exact hf
  | li => exact h
  | add => exact h
  | sub => exact h

/-- The fence restores coherence from any state. -/
theorem coh_fence (ptb : Nat) (t : TSt) : Coh ptb (execT ptb .fence t).1 := by
  intro u pa hu; simp [execT] at hu

/-- Dynamic discipline: every page-table store is immediately followed by a fence. -/
def FencedOK (ptb : Nat) : List Basic → MSt → Prop
  | [], _ => True
  | [b], m => ptStore ptb b m = false
  | b :: c :: bs, m =>
    if ptStore ptb b m then c = .fence ∧ FencedOK ptb bs (execR ptb b m)
    else FencedOK ptb (c :: bs) (execR ptb b m)

/-- **Fence sufficiency.** From a coherent state, a fenced program computes
exactly the reference (always-walk) result, and ends coherent. -/
theorem fenced_sound (ptb : Nat) : ∀ (bs : List Basic) (t : TSt), Coh ptb t →
    FencedOK ptb bs t.m → (runT ptb bs t).1.m = runR ptb bs t.m ∧ Coh ptb (runT ptb bs t).1
  | [], t, h, _ => ⟨rfl, h⟩
  | [b], t, h, hf => by
    simp only [FencedOK] at hf
    simp only [runT, runR]
    exact ⟨agree_step h b, coh_step h b hf⟩
  | b :: c :: bs, t, h, hf => by
    simp only [FencedOK] at hf
    split at hf
    · obtain ⟨rfl, hf⟩ := hf
      have e1 := agree_step h b
      have hc := coh_fence ptb (execT ptb b t).1
      have e2 : (execT ptb .fence (execT ptb b t).1).1.m = execR ptb .fence (execR ptb b t.m) := by
        simp only [execT, execR, execB]; exact e1
      have ih := fenced_sound ptb bs _ hc (by rw [e2]; exact hf)
      simp only [runT, runR]; rw [← e2]; exact ih
    · next hp =>
      have ih := fenced_sound ptb (c :: bs) _ (coh_step h b (by simpa using hp)) (by rw [agree_step h b]; exact hf)
      simp only [runT, runR] at ih ⊢; rw [← agree_step h b]; exact ih

/-! ## Necessity -/

def fenceFree : List Basic → Bool
  | [] => true
  | .fence :: _ => false
  | _ :: bs => fenceFree bs

theorem xl_keep {ptb : Nat} {t : TSt} {v pa : Nat} (h : t.tlb v = some pa) (w : Nat) :
    (xl ptb t w).2.1 v = some pa := by
  unfold xl; split
  · exact h
  · simp only; split
    · next e => subst e; simp_all
    · exact h

/-- **No fence, no forgetting.** A cached translation survives every
fence-free program, whatever it stores (page-table entries included). -/
theorem tlb_persists (ptb : Nat) {v pa : Nat} : ∀ (bs : List Basic) (t : TSt),
    fenceFree bs = true → t.tlb v = some pa → (runT ptb bs t).1.tlb v = some pa
  | [], _, _, h => h
  | b :: bs, t, hf, h => by
    cases b with
    | fence => simp [fenceFree] at hf
    | ld rd ra => exact tlb_persists ptb bs _ hf (xl_keep h _)
    | st ra rs => exact tlb_persists ptb bs _ hf (xl_keep h _)
    | ldw => exact tlb_persists ptb bs _ hf (xl_keep h _)
    | stw => exact tlb_persists ptb bs _ hf (xl_keep h _)
    | li => exact tlb_persists ptb bs _ hf h
    | add => exact tlb_persists ptb bs _ hf h
    | sub => exact tlb_persists ptb bs _ hf h

theorem runT_append (ptb : Nat) (as bs : List Basic) (t : TSt) :
    (runT ptb (as ++ bs) t).1 = (runT ptb bs (runT ptb as t).1).1 := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, runT]; exact ih _

/-- **Fence necessity.** Once `v ↦ pa` is cached, after *any* fence-free code
(including stores that remap `v`), a load through `v` returns the stale word
`mem pa`. The reference returns `mem (walk v)`; whenever the remap changed the
mapping to a word with different contents, the fence-free program is wrong. -/
theorem fence_necessary (ptb : Nat) (bs : List Basic) (t : TSt) {v pa rd ra : Nat}
    (hf : fenceFree bs = true) (hv : t.tlb v = some pa)
    (hr : (runT ptb bs t).1.m.regs ra = v) :
    (runT ptb (bs ++ [.ld rd ra]) t).1.m.regs rd = (runT ptb bs t).1.m.mem pa := by
  rw [runT_append]
  have hp := tlb_persists ptb bs t hf hv
  simp only [runT, execT, xl, hr, hp, upd, if_pos]

/-! ## Remapping a page -/

/-- The concrete start: page table with `v = 0` mapped to word
`100` (contents 7), word `200` holds 9, page table at `ptb = 1000` lives at
`1000 + 0`. The PTE itself is reached through virtual page `1000`, mapped to
physical `1000` by entry `2000`. TLB caches `0 ↦ 100`. -/
def st0 : TSt :=
  ⟨⟨fun _ => 0, fun a => if a = 1000 then 100 else if a = 2000 then 1000 else
      if a = 100 then 7 else if a = 200 then 9 else 0⟩,
   fun u => if u = 0 then some 100 else none⟩

/-- Remap page `0` to word `200` via its PTE at virtual `1000`, then read it into r19. -/
def remapCode (fenced : Bool) : Stmt :=
  let write := Stmt.seq (.seq (.basic (.li 16 1000)) (.basic (.li 17 200))) (.basic (.st 16 17))
  let update := if fenced then .seq write (.basic .fence) else write
  .seq (.seq update (.basic (.li 18 0))) (.basic (.ld 19 18))

theorem st0_coh : Coh 1000 st0 := by
  intro u pa h; simp only [st0] at h; split at h
  · cases h; subst_vars; rfl
  · cases h

/-- **Concrete stale read.** Without the fence the program reads 7 (old word
100); the architecture says 9 (new word 200). -/
theorem stale_witness :
    (runT 1000 (basics (remapCode false)) st0).1.m.regs 19 = 7 ∧
    (runR 1000 (basics (remapCode false)) st0.m).regs 19 = 9 := by
  constructor <;> rfl

/-- **With the fence** the TLB machine gives the architectural answer 9. -/
theorem fenced_witness :
    (runT 1000 (basics (remapCode true)) st0).1.m.regs 19 = 9 ∧
    (runR 1000 (basics (remapCode true)) st0.m).regs 19 = 9 := by
  constructor <;> rfl

/-- **Exact cost on the TLB machine** of the fenced remap: 6 instructions, one
data load plus two page walks (PTE page `1000` and page `0` both miss after the
flush), one store, one flush. -/
theorem fenced_cost : (runT 1000 (basics (remapCode true)) st0).2 = mk 6 3 1 0 1 := by
  apply cost_ext <;> rfl

end FormLang.Sys.Tlb
