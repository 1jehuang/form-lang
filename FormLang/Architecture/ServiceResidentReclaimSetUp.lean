import FormLang.Architecture.ServiceResidentReclaimClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter)
open Scrub (reset)

private structure Frame (top d : Nat) (x : XSt) : Prop where
  lo : 48 ≤ top
  hi : top ≤ 0x11b900
  sp : x.r RSP = top - 8*d
  arg : x.r 7 = 0x11b900/8
  count : x.r 6 = 256
  hot : ∀ j, j < 256 → Hit x.m (address j) true
  slots : ∀ a, top - 48 ≤ a → a < top → ∀ w, Hit x.m a w

private theorem save {top d r : Nat} {x : XSt} (h : Frame top d x) (hd : d < 6)
    (hr : r ≠ RSP) (f : fetchX reset (Int.ofNat d) = some (.push r)) :
    ∃ y, Slice (5+d) (Int.ofNat d) x (Int.ofNat (d+1)) y 1 ∧ Frame top (d+1) y := by
  have lo := h.lo
  have hi := h.hi
  have sp := h.sp
  obtain ⟨s,regs,m,st⟩ := Dispatch.Low.pushSlot (t := x) hr
    (h.slots _ (by omega) (by omega) true)
  refine ⟨_, .cons f (by simp [next]) ?_ .nil,
    lo,hi,s.trans (by omega),(regs 7 (by decide)).trans h.arg,
    (regs 6 (by decide)).trans h.count,fun j hj => st.hit (h.hot j hj),
    fun a l u w => st.hit (h.slots a l u w)⟩
  intro j hj
  rw [m,ite_eq_right (by omega),X86.upd,ite_eq_right (by unfold address; omega)]

private theorem init {top : Nat} {x : XSt} (h : Frame top 6 x) :
    ∃ y, Slice 11 6 x 11 y 5 ∧ Cursor y 0 := by
  refine ⟨_, .cons (i := .movI 15 0) (r := 7) rfl rfl (quiet rfl (by intros; omega))
    (.cons (i := .movI 0 1) (r := 8) rfl rfl (quiet rfl (by intros; omega))
    (.cons (i := .movI 10 0) (r := 9) rfl rfl (quiet rfl (by intros; omega))
    (.cons (i := .lea 11 6 10) (r := 10) rfl rfl (quiet rfl (by intros; omega))
    (.cons (i := .lea 3 7 10) (r := 11) rfl rfl (quiet rfl (by intros; omega)) .nil)))),
    rfl,rfl,rfl,h.arg,h.count,h.hot,?_⟩
  intro j hj
  have := h.lo
  have := h.sp
  exact h.slots (x.r RSP + 8*j) (by omega) (by omega) false

theorem setup {x : XSt} (h : Ready x) : ∃ y, Slice 5 0 (enter x) 11 y 11 ∧ Cursor y 0 := by
  have a := (ServiceResidentReset.issue h.toCallReady).abi
  have := h.lo
  have := h.hi
  have start : Frame (x.r RSP-8) 0 (enter x) := by
    refine ⟨by omega,by omega,a.sp,a.arg,a.count,?_,a.slots⟩
    intro j hj
    rw [show address j = 8*(0x11b900/8+j) by unfold address; omega]
    exact a.data j hj
  obtain ⟨_,s₁,b⟩ := save (r := 3) start (by decide) (by decide) rfl
  obtain ⟨_,s₂,c⟩ := save (r := 5) b (by decide) (by decide) rfl
  obtain ⟨_,s₃,d⟩ := save (r := 12) c (by decide) (by decide) rfl
  obtain ⟨_,s₄,e⟩ := save (r := 13) d (by decide) (by decide) rfl
  obtain ⟨_,s₅,f⟩ := save (r := 14) e (by decide) (by decide) rfl
  obtain ⟨_,s₆,g⟩ := save (r := 15) f (by decide) (by decide) rfl
  obtain ⟨y,t,cursor⟩ := init g
  exact ⟨y,s₁.join (s₂.join (s₃.join (s₄.join (s₅.join (s₆.join t))))),cursor⟩

#print axioms setup

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
