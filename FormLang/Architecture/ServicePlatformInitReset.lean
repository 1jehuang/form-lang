import FormLang.Architecture.ServicePlatformInitABI
import FormLang.Backend.X64ResetAccess

namespace FormLang.Architecture.ServicePlatformInitReset
open ServicePlatformInitABI Backend.X64

def enter (x : XSt) := BootCallSite.call ((((flags x false false).set RSP (x.r RSP - 8)).set 7 0xc0040).set 6 14) 0x100420

def ledger (x : XSt) := fun j => x.m.mem (8*j)

private def aligned (x : XSt) := (((flags x false false).set RSP (x.r RSP - 8)).set 7 0xc0040).set 6 14

private theorem entry {x : XSt} (sp : x.r RSP = 0x10cf48) (hot : Quota.Low.Hot x)
    (stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w) :
    Scrub.Low.RangeCall 0x10cf38 0xc0040 14 (enter x) ∧
    Dispatch.Low.Stable x (enter x) ∧
    (enter x).m.mem = X86.upd x.m.mem 0x10cf38 0x100420 ∧
    ∀ q, q ≠ RSP → (enter x).r q = (aligned x).r q := by
  let t := aligned x
  have slot : t.r RSP - 8 = 0x10cf38 := by change x.r RSP - 8 - 8 = _; rw [sp]
  obtain ⟨rsp,regs,_,mem,stable⟩ := BootCallSite.call_step t 0x100420 (by
    rw [slot]; exact stack _ (by decide) (by decide) true)
  rw [slot] at rsp mem
  have st : Dispatch.Low.Stable x (enter x) :=
    (show Dispatch.Low.Stable x t from ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩).trans stable
  have call : Scrub.Low.RangeCall 0x10cf38 0xc0040 14 (enter x) := by
    refine ⟨regs 7 (by decide),regs 6 (by decide),rsp,?_,?_⟩
    · intro i hi; exact st.hit (hot _ (.inr (by omega)) true)
    · intro a lo hi w; exact st.hit (stack a (by omega) (by omega) w)
  exact ⟨call,st,mem,regs⟩

open Scrub.Low.Access (Startup)

/-- Includes the initial PUSH, the last POP and even the empty prefix. The
return slot is outside this routine's save area. No suffix premise. -/
theorem prefix_safe {x : XSt} {p y k} (sp : x.r RSP = 0x10cf48) (hot : Quota.Low.Hot x)
    (stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w)
    (steps : XSteps Scrub.reset 0 (enter x) p y k) :
    Dispatch.Low.Stable (enter x) y ∧ (∀ a, ¬Startup a → y.m.mem a = (enter x).m.mem a) ∧
    ∀ i, fetchX Scrub.reset p = some i → Scrub.Low.Access.allowed p i ∧
      ∀ a w, Scrub.Low.Access.attempt y i = some (a,w) → a % 8 = 0 ∧
        ∀ d < 8, Startup (a+d) ∧ X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  obtain ⟨call,st,_,_⟩ := entry sp hot stack
  refine Scrub.Low.Access.startup call.sp call.arg call.count ?_ steps
  intro a use w
  apply st.hit
  rcases use with slot|row
  · exact stack a (by omega) (by omega) w
  · exact hot a (.inr row) w

/-- Include the caller's return-slot write even for the empty reset prefix. -/
theorem prefix_frame {x : XSt} {p y k} (sp : x.r RSP = 0x10cf48) (hot : Quota.Low.Hot x)
    (stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w)
    (steps : XSteps Scrub.reset 0 (enter x) p y k) : Frame x y := by
  obtain ⟨_,_,mem,_⟩ := entry sp hot stack
  obtain ⟨_,keep,_⟩ := prefix_safe sp hot stack steps
  intro a ha
  unfold Keep at ha
  rw [keep a (by unfold Startup; omega),mem]
  exact ite_eq_right (show a ≠ 0x10cf38 by omega)

theorem run {x : XSt} {r m} (sp : x.r RSP = 0x10cf48) (hot : Quota.Low.Hot x)
    (stack : ∀ a, 0x10c000 ≤ a → a < 0x10d000 → ∀ w, Dispatch.Low.Hit x.m a w)
    (words : ∀ r q, homeO r = some q → x.r q < 2^64) (fits : Quota.Low.Fits (ledger x))
    (reset : Sys.KBootQuota.Reset r (ledger x) 0xc0040 14 m) :
    ∃ y, XSteps Scrub.reset 0 (enter x) 28 y 173 ∧ fetchX Scrub.reset 28 = some .ret ∧
      Guest.RetAccess.destination y = some 0x100420 ∧ State (back y) m ∧ Frame x (back y) := by
  obtain ⟨call,st,mem,regs⟩ := entry sp hot stack
  obtain ⟨y,steps,ret,h⟩ := Scrub.Low.range_at call (by decide) (by decide) (.inr (by decide))
  have ctx := st.trans h.stable
  have outside (a) (ha : a < 0x10cf08 ∨ 0x10cf40 ≤ a)
      (ne : ∀ i, i < 14 → a ≠ 8*(0xc0040+i)) : y.m.mem a = x.m.mem a := by
    rw [h.frame a (by omega) ne, mem, X86.upd, ite_eq_right (by omega)]
  obtain ⟨_,_,_,spec⟩ := reset
  have agree (j) (hj : 8*j < 0x10cf08 ∨ 0x10cf40 ≤ 8*j) : y.m.mem (8*j) = m j := by
    rw [spec]; split
    · rename_i inside
      simpa only [Nat.add_sub_of_le inside.1] using h.clear (j-0xc0040) (by omega)
    · exact outside _ hj (by intros; omega)
  refine ⟨y,steps,ret,?_,?_,?_⟩
  · rw [Guest.RetAccess.destination,h.sp,Dispatch.Low.translate (ctx.hit (stack 0x10cf38
        (by decide) (by decide) false))]
    apply congrArg some
    rw [h.frame _ (.inr (by decide)) (by intros; omega),mem]; rfl
  · refine ⟨?_,fun a lo hi w => ctx.hit (stack a lo hi w),fun p hp w => ctx.hit (hot p hp w),
      ?_,?_,?_,?_,?_⟩
    · change y.r RSP + 8 = _; rw [h.sp]
    · intro r q eq
      have bound := h.words (by
        intro r q eq
        by_cases hp : q = RSP
        · subst q; rw [call.sp]; decide
        rw [regs q hp]
        by_cases a : q = 6
        · subst q; exact (by decide : 14 < 2^64)
        by_cases b : q = 7
        · subst q; exact (by decide : 0xc0040 < 2^64)
        simpa [aligned,a,b,hp] using! words r q eq) r q eq
      by_cases hp : q = RSP
      · subst q; change y.r RSP + 8 < _; rw [h.sp]; decide
      simpa [back,exec1,hp] using bound
    · intro j hj
      apply agree
      rcases hj with e|e
      · subst j; decide
      · omega
    · intro j hj; rw [spec]; split
      · decide
      · exact fits j hj
    · intro i; apply agree; cases i <;> decide
    · intro i; apply agree; cases i <;> decide
  · intro a ha; exact outside a ha.2.2 (by have := ha.1; intros; omega)

#print axioms prefix_safe
#print axioms prefix_frame
#print axioms run
end FormLang.Architecture.ServicePlatformInitReset
