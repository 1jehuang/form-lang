import FormLang.Stage2.HostPortGuestStart
import FormLang.Stage2.TermParserGuestRecords

/-!
# Recover the nested physical frame from a fetched RET

`records_of_return` works for any verified no-port module. In particular
we need no source termination or arithmetic hypothesis and do not assume
that the guest obeyed the ABI. The only interior premise below is the
actual run from the CALL target to the instruction after that CALL.
-/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxExec (State arena bank returnIP)
open LinuxSeed (guestWords hostWords)
open SimdGuest.Host (lower)
open Deep (Cell places)

variable {bs : Bytes} {w : Window} {x a b : State} {d : Deep w 248} {start n i p : Nat} {t : Isa.MSt}

theorem same_env (d : Deep w 248) : d.window.env = w.env := by unfold Deep.window; rfl

theorem of_return {g : LinuxExec.Window} {id code} (guest : LinuxExec.Guest bs id start code)
    (entry : LinuxExec.Entry g a) (run : LinuxExec.Steps bs g.env start a returnIP b n) :
    ∃ t, LinuxExec.Returned g a t b start := by
  obtain ⟨_,t,_,ret⟩ := TermParserGuest.records_of_return guest (by decide : (0:Int) ≤ 0)
    (by omega) entry.rel run
  exact ⟨t,ret⟩

theorem Start.returned (h : Start bs d x start a)
    (run : LinuxExec.Steps bs w.env start a returnIP b n) :
    ∃ t, LinuxExec.Returned d.window a t b start := by
  obtain ⟨_,g⟩ := h.guest
  rw [← same_env d] at run
  exact of_return (g := d.window) g h.toEntry run

/-- None of the 27 guest home addresses overlap any of the three pushed
registers. Guest RAM is physically disjoint from the same saves. -/
private theorem saved_outside (d : Deep w 248) (hi : Cell w i) (lo : w.sp-32 ≤ i)
    (hit : p ∈ places w i) : d.window.Outside p := by
  intro j hj
  cases hj with
  | reg hr =>
    have := d.space
    exact d.separate (d.home hr) hi (.inl (by unfold bank; omega)) _ hit
  | ram hj =>
    change p ∉ places w (arena _)
    rw [d.ram_places hj]
    exact d.not_guest hi hj hit

/-- All bytes except the private stack and the upper guest arena are
preserved from the actual dispatch state, not just from guest entry. -/
theorem Start.frame (h : Start bs d x start a) (ret : LinuxExec.Returned d.window a t b start)
    (fixed : ¬(Private w p ∧ OffRAM w p)) (outside : ∀ j, j < guestWords → p ∉ w.ps (arena j)) :
    b.mem p = x.mem p := by
  refine (ret.frame p ?_).trans (h.saved.frame p fixed)
  intro j hj
  cases hj with
  | reg hr => exact fun hit => fixed (d.confined (d.home hr) hit)
  | ram hj =>
    change p ∉ places w (arena _)
    rw [d.ram_places hj]; exact outside _ hj

theorem Start.low (h : Start bs d x start a) (ret : LinuxExec.Returned d.window a t b start)
    (hi : i < guestWords) (hit : p ∈ w.ps (lower i)) : b.mem p = x.mem p := by
  refine h.frame ret (fun both => both.2 i (Nat.lt_trans hi (by decide)) hit) ?_
  intro j hj hp
  exact w.separate _ _ hi (.inl (.ram hj)) p hp hit

theorem Start.off (h : Start bs d x start a) (ret : LinuxExec.Returned d.window a t b start)
    (ram : OffRAM w p) (deep : ¬Private w p) : b.mem p = x.mem p := by
  refine h.frame ret (fun both => deep both.1) ?_
  intro j hj
  rw [← upper]
  exact ram _ (by unfold guestWords hostWords at *; omega)

/-- Exact state needed by the launcher's ADD and three POPs. -/
structure Back {w : Window} (d : Deep w 248) (x b : State) : Prop where
  sp : (b.reg .rsp).toNat = w.sp-256+8
  df : b.df = false
  bp : d.window.word b.mem (w.sp-16) = (x.reg .rbp).toNat
  base : d.window.word b.mem (w.sp-24) = (x.reg .r15).toNat
  limit : d.window.word b.mem (w.sp-32) = (x.reg .r14).toNat
  keep12 : b.reg .r12 = x.reg .r12
  keep13 : b.reg .r13 = x.reg .r13

theorem Start.back (h : Start bs d x start a) (ret : LinuxExec.Returned d.window a t b start) :
    Back d x b := by
  obtain ⟨bp,base,limit⟩ := cells d
  have same {i} (hi : Cell w i) (lo : w.sp-32 ≤ i) :
      d.window.word b.mem i = d.window.word a.mem i :=
    d.equal fun _ hit => ret.frame _ (saved_outside d hi lo hit)
  have sp : b.reg .rsp = a.reg .rsp + 8 := ret.back.2.1
  refine ⟨?_,ret.back.2.2.2,(same bp (by omega)).trans h.saved.bp,
    (same base (by omega)).trans h.saved.base,(same limit (Nat.le_refl _)).trans h.saved.limit,
    (ret.keep .r12 (by decide) (by decide) (by decide)).trans h.keep12,
    (ret.keep .r13 (by decide) (by decide) (by decide)).trans h.keep13⟩
  have := w.canonical
  rw [sp,UInt64.toNat_add,h.sp]
  exact Nat.mod_eq_of_lt (by omega : w.sp-256+8 < 2^64)

end FormLang.Stage2.HostPort.Invoke
