import FormLang.Machine.SlotFit
import FormLang.Machine.ReturnStack

namespace FormLang.Machine.PushGuard
open Proc

private theorem away (m : RAM) (p v a : Word) (h : p.toNat + 8 ≤ 2^64)
    (d : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) : writeLE m p v 8 a = m a := by
  apply write_away
  intro i hi e
  subst a
  rw [UInt64.toNat_add, UInt64.toNat_ofNat'] at d
  omega

private theorem saves (r : Regs) (f : Frame) (i k : Nat) (rs : List Reg)
    (cap : k ≤ 4000) (fit : i + rs.length ≤ k)
    (room : (frameSize k).toNat ≤ f.bp.toNat) :
    (saveArgs r f i rs).bp = f.bp ∧ (saveArgs r f i rs).sp = f.sp ∧
    ∀ a : Word, (a.toNat < f.bp.toNat - (frameSize k).toNat ∨ f.bp.toNat ≤ a.toNat) →
      (saveArgs r f i rs).mem a = f.mem a := by
  induction rs generalizing f i with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at fit
    obtain ⟨b,s,m⟩ := ih (f.write i (r x)) (i+1) (by omega) room
    refine ⟨b,s,fun a d => (m a d).trans ?_⟩
    obtain ⟨e,l⟩ := SlotFit.slot_extent cap (show i < k by omega)
    have u : (f.bp - 8 * UInt64.ofNat (i+1)).toNat = f.bp.toNat - 8*(i+1) := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,e]; omega),e]
    have bound := f.bp.toNat_lt
    apply away f.mem (f.bp - 8 * UInt64.ofNat (i+1)) (r x) a <;> omega

def Extent (f g : Frame) (bytes k : Nat) : Prop :=
  g.bp.toNat = f.sp.toNat - bytes ∧ g.sp.toNat = g.bp.toNat - (frameSize k).toNat ∧
  ∀ a : Word, (a.toNat < g.sp.toNat ∨ f.sp.toNat ≤ a.toNat) → g.mem a = f.mem a

private theorem sub8 (p : Word) (h : 8 ≤ p.toNat) : (p-8).toNat = p.toNat - 8 :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem entry {f : Frame} {n k next : Nat} {r : Regs} {y : Out}
    (a : (Stmt.enter n k).eval next f r = some y) (fit : n ≤ k) (cap : k ≤ 4000)
    (room : 8 + (frameSize k).toNat ≤ f.sp.toNat) : Extent f y.frame 8 k := by
  simp only [Stmt.eval, Option.some.injEq] at a
  subst y
  let g : Frame := ⟨writeLE f.mem (f.sp-8) f.bp 8,f.sp-8,f.sp-8-frameSize k⟩
  have b : g.bp.toNat = f.sp.toNat - 8 := sub8 _ (by omega)
  have h : (frameSize k).toNat ≤ g.bp.toNat := by omega
  have s : g.sp.toNat = g.bp.toNat - (frameSize k).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  obtain ⟨u,v,m⟩ := saves r g 0 k (args.take n) cap (by simp; omega) h
  change Extent f (saveArgs r g 0 (args.take n)) 8 k
  unfold Extent
  rw [u,v]
  refine ⟨b,s,fun p d => (m p (by omega)).trans ?_⟩
  have bound := f.sp.toNat_lt
  apply away f.mem g.bp f.bp p <;> omega

theorem setup {f : Frame} {pc q next k : Nat} {vs : List Val} {r t : Regs} {x y : Out}
    (c : (Stmt.call q vs).eval pc f r = some x)
    (a : (Stmt.enter vs.length k).eval next x.frame t = some y)
    (fit : vs.length ≤ k) (cap : k ≤ 4000)
    (room : 16 + (frameSize k).toNat ≤ f.sp.toNat) : Extent f y.frame 16 k := by
  have e : x.frame = f.push (UInt64.ofNat pc) := by
    simp only [Stmt.eval, Option.some.injEq] at c
    subst x; rfl
  rw [e] at a
  have p := sub8 f.sp (by omega)
  obtain ⟨b,s,m⟩ := entry a fit cap (by change _ ≤ (f.sp-8).toNat; omega)
  simp only [Frame.push] at b m
  refine ⟨by omega,s,fun z d => (m z (by omega)).trans ?_⟩
  have bound := f.sp.toNat_lt
  apply away f.mem (f.sp-8) (UInt64.ofNat pc) z <;> omega

def Above (cut : Nat) (f g : Frame) : Prop :=
  ∀ a : Word, cut ≤ a.toNat → g.mem a = f.mem a

theorem Above.trans {f g h : Frame} {lo hi : Nat} (u : Above hi f g)
    (v : Above lo g h) (le : lo ≤ hi) : Above hi f h :=
  fun a ha => (v a (Nat.le_trans le ha)).trans (u a ha)

theorem Extent.ancestor {f g : Frame} {bytes k cut : Nat} (e : Extent f g bytes k)
    (h : f.sp.toNat ≤ cut) : Above cut f g :=
  fun a ha => e.2.2 a (.inr (Nat.le_trans h ha))

/-- A body preserving BP and bytes from entry BP upward protects both saved
words and all older frames. No restriction on its final SP. -/
theorem exit {f g h : Frame} {pc fall k : Nat} {v : Val} {r : Regs} {o : Out}
    (e : Extent f g 16 k) (room : 16 ≤ f.sp.toNat) (saved : ReturnStack.Saved f g pc)
    (bp : h.bp = g.bp) (body : Above g.bp.toNat g h) (bound : pc < 2^64)
    (l : (Stmt.leave v).eval fall h r = some o) :
    o.pc = pc ∧ o.frame.bp = f.bp ∧ o.frame.sp = f.sp ∧
    o.outputs = [(.ax,v.get h)] ∧ Above f.sp.toNat f o.frame := by
  have base := e.1
  have top := f.sp.toNat_lt
  have p : ReturnStack.Preserves g h := by
    refine ⟨bp,fun d hd i hi => body _ ?_⟩
    rcases hd with rfl | rfl <;>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat] <;> omega
  obtain ⟨pc',b,s,out⟩ := ReturnStack.restore saved p bound l
  refine ⟨pc',b,s,out,?_⟩
  simp only [Stmt.eval, Option.some.injEq] at l
  subst o
  exact (e.ancestor (Nat.le_refl _)).trans body (by omega)

end FormLang.Machine.PushGuard
