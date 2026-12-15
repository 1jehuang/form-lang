import FormLang.Architecture.ServicePlatformStep

namespace FormLang.Architecture.ServicePlatformWrapPrepare
open Backend.X64 ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitPrefix
open ServicePlatformStep Sys.KBootQuota

private theorem highStore {initial ram x a v} (h : ServicePlatform.Handoff initial ram)
    (live : Intact ram x) (hi : 0x400000 ≤ a) : Intact ram (put x a v) := by
  have frame : Frame (ServicePlatformInitInput.input ram) (put x a v) := by
    intro j hj
    simp only [put, X86.upd, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj.1 hi)), live.frame j hj]
  exact ⟨frame, ServicePlatformInitWindows.wrapper h frame, ServicePlatformInitFetch.read h frame⟩

private theorem overwrite (f : Nat → Nat) (u v : Nat) :
    X86.upd (X86.upd f 0 u) 0 v = X86.upd f 0 v := by
  funext r
  by_cases e : r = 0 <;> simp [X86.upd, e]

section
set_option maxRecDepth 8192

private theorem curSite (i : Bool) : Site (reservePC i - 75) (.store 0x4001e0 (64 + 4*i.toNat)) 12 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 75 - 0x10040d)).take 12 =
      [72, 199, 4, 37, 224, 1, 64, 0, 64, 0, 0, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 75 - 0x10040d)).take 12 =
      [72, 199, 4, 37, 224, 1, 64, 0, 68, 0, 0, 0] by decide]
    intro tail
    rfl

private theorem capSite (i : Bool) : Site (reservePC i - 63) (.store (0x600200 + 56*i.toNat) 257) 12 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 63 - 0x10040d)).take 12 =
      [72, 199, 4, 37, 0, 2, 96, 0, 1, 1, 0, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 63 - 0x10040d)).take 12 =
      [72, 199, 4, 37, 56, 2, 96, 0, 1, 1, 0, 0] by decide]
    intro tail
    rfl

private theorem gasSite (i : Bool) : Site (reservePC i - 51) (.load 0 (8*(data i + 2))) 8 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 51 - 0x10040d)).take 8 =
      [72, 139, 4, 37, 16, 112, 16, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 51 - 0x10040d)).take 8 =
      [72, 139, 4, 37, 16, 16, 17, 0] by decide]
    intro tail
    rfl

private theorem cmpSite (i : Bool) : Site (reservePC i - 43) (.cmp 256) 6 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 43 - 0x10040d)).take 6 =
      [72, 61, 0, 1, 0, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 43 - 0x10040d)).take 6 =
      [72, 61, 0, 1, 0, 0] by decide]
    intro tail
    rfl

private theorem jaSite (i : Bool) : Site (reservePC i - 37) (.ja (0x101050 - (reservePC i - 31))) 6 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 37 - 0x10040d)).take 6 =
      [15, 135, 4, 12, 0, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 37 - 0x10040d)).take 6 =
      [15, 135, 145, 11, 0, 0] by decide]
    intro tail
    rfl

private theorem incSite (i : Bool) : Site (reservePC i - 31) .inc 3 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 31 - 0x10040d)).take 3 =
      [72, 255, 192] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 31 - 0x10040d)).take 3 =
      [72, 255, 192] by decide]
    intro tail
    rfl

private theorem saveSite (i : Bool) : Site (reservePC i - 28) (.save (0x101000 + 8*i.toNat)) 8 := by
  cases i
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC false - 28 - 0x10040d)).take 8 =
      [72, 137, 4, 37, 0, 16, 16, 0] by decide]
    intro tail
    rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [show (caller.data.toList.drop (reservePC true - 28 - 0x10040d)).take 8 =
      [72, 137, 4, 37, 8, 16, 16, 0] by decide]
    intro tail
    rfl

end

/-- The unsigned guard falls through even at the inclusive gas limit. -/
theorem run {initial ram x i} (h : ServicePlatform.Handoff initial ram) (live : Intact ram x)
    (fuel : x.m.mem (8*(data i + 2)) ≤ 256) :
    Path ram (reservePC i - 75) x (reservePC i - 20) (prepare x i) 7 := by
  let a := put x 0x4001e0 (64 + 4*i.toNat)
  let b := put a (0x600200 + 56*i.toNat) 257
  let g := x.m.mem (8*(data i + 2))
  let c := b.set 0 g
  let d := flags c (decide (g < 256)) (decide (g = 256))
  let e := flags (d.set 0 (g+1)) d.cf false
  have la : Intact ram a := highStore h live (by decide)
  have lb : Intact ram b := highStore h la (by omega)
  have lc : Intact ram c := ⟨lb.frame, lb.wrapper, lb.reads⟩
  have ld : Intact ram d := ⟨lb.frame, lb.wrapper, lb.reads⟩
  have le : Intact ram e := ⟨lb.frame, lb.wrapper, lb.reads⟩
  have small : g ≤ 256 := fuel
  have p : 75 ≤ reservePC i := by cases i <;> decide
  have s0 : Path ram (reservePC i - 75) x (reservePC i - 63) a 1 := (curSite i).run live (by
    rw [show reservePC i - 75 + 12 = reservePC i - 63 by omega]
    rfl)
  have s1 : Path ram (reservePC i - 63) a (reservePC i - 51) b 1 := (capSite i).run la (by
    rw [show reservePC i - 63 + 12 = reservePC i - 51 by omega]
    rfl)
  have s2 : Path ram (reservePC i - 51) b (reservePC i - 43) c 1 := (gasSite i).run lb (by
    rw [show reservePC i - 51 + 8 = reservePC i - 43 by omega]
    have same : b.m.mem (8*(data i + 2)) = g := by cases i <;> rfl
    rw [wrap, same])
  have s3 : Path ram (reservePC i - 43) c (reservePC i - 37) d 1 := (cmpSite i).run lc (by
    rw [show reservePC i - 43 + 6 = reservePC i - 37 by omega]
    rfl)
  have s4 : Path ram (reservePC i - 37) d (reservePC i - 31) d 1 := (jaSite i).run ld (by
    rw [show reservePC i - 37 + 6 = reservePC i - 31 by omega]
    rw [wrap]
    rcases Nat.lt_or_eq_of_le small with lt | eq
    · simp [d, flags, lt]
    · simp [d, flags, eq])
  have s5 : Path ram (reservePC i - 31) d (reservePC i - 28) e 1 := (incSite i).run ld (by
    rw [show reservePC i - 31 + 3 = reservePC i - 28 by omega]
    rw [wrap, show d.r 0 = g by rfl, Nat.mod_eq_of_lt (show g+1 < 2^64 by omega)]
    simp [e])
  have s6 : Path ram (reservePC i - 28) e (reservePC i - 20) (prepare x i) 1 := (saveSite i).run le (by
    rw [show reservePC i - 28 + 8 = reservePC i - 20 by omega]
    rw [wrap, show e.r 0 = g+1 by rfl]
    simp only [prepare, put, e, d, c, b, a, flags, XSt.set, overwrite]
    rfl)
  exact (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6

end FormLang.Architecture.ServicePlatformWrapPrepare
