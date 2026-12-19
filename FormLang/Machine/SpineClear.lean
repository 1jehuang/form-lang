import FormLang.Machine.Spine

namespace FormLang.Machine.SpineClear
open Proc Spine GateOrigins PhysicalFetch

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {s : Site} {x y : Out}

private theorem slot {g : Frame} {n r a : Nat} (sm : Ceiling top)
    (lay : Layout top n g.bp g.sp) (cap : n ≤ 4000) (fit : r < n)
    (low : a < floor) : away (g.slot r) 8 (UInt64.ofNat a) := by
  intro j hj eq
  obtain ⟨hd, hl⟩ := SlotFit.slot_extent cap fit
  obtain ⟨lo, size, hi⟩ := lay
  have bound := sm.small
  unfold floor at low lo
  have e := congrArg UInt64.toNat eq
  rw [Frame.slot, UInt64.toNat_add, UInt64.toNat_sub, hd, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat'] at e
  have shift : 2^64 - 8*(r+1) + g.bp.toNat = (g.bp.toNat - 8*(r+1)) + 2^64 := by omega
  rw [shift, Nat.add_mod_right] at e
  omega

theorem clear (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt) :
    BeforeFrame.Clear f x.frame s.stmt := by
  have below : (text f).limit ≤ floor := by
    have := (BootElf.checked h.elf).2.2.2.1
    change 0x100000 + BootElf.textSize f ≤ 0x12d000
    omega
  have ok := sizes s loc.valid
  have cap := SlotFit.limit ok
  have lay := loc.frame
  cases e : s.stmt <;> rw [e] at ok allow <;> simp only [Allowed] at allow
  case enter n m =>
    apply BeforeFrame.enterClear
    obtain ⟨eq,hn,_⟩ := SlotFit.enter ok
    rw [eq] at allow
    have := (SlotFit.frameSize_bounds cap).1
    rw [List.length_take]
    omega
  case call => exact BeforeFrame.callClear _ _ (by omega)
  all_goals
    intro a lo hi
    try exact True.intro
  case store =>
    refine allow _ (.inr ?_)
    have small : a < 2^64 := by unfold floor at below; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    exact ⟨lo,hi⟩
  all_goals
    simp only [FrameAt, e] at lay
    simp only [SlotFit.bounded, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact slot sm lay.1 cap (by omega) (by omega)

theorem before {p : Nat × CPU} (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (sm : Ceiling top) (loc : At k sz top x (.site s)) (allow : Allowed f top x.frame s.stmt)
    (agree : Agrees p x) (init : intact f p.2.f.mem) :
    Before f (safe f) s.cost p.1 p.2 := by
  have pc : p.1 = s.pc := agree.1.trans loc.pc
  rw [pc]
  apply BeforeFrame.before init (valid_of_chain h.translated (show s ∈ k.sites from loc.valid))
  rw [agree.2.1]
  exact clear h sizes sm loc allow

end FormLang.Machine.SpineClear
