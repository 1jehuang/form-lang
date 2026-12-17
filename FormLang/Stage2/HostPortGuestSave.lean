import FormLang.Stage2.HostPortGuestMachine
import FormLang.Stage2.HostPortGuestWindow

/-! Fetch the three PUSH instructions, tracking both virtual save locations
and the physical byte frame for every later bank initialization write. -/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open Hardware MemoryAccess
open LinuxExec (State)
open LinuxSeed (verify)
open Deep (Cell)

variable {bs : Bytes} {w : Window} {x y : State} {m : Ram} {a : Nat} {d : Deep w 248}

def Stacked (w : Window) (x : State) (m : Ram) : Prop :=
  ∀ p, ¬(Private w p ∧ OffRAM w p) → m p = x.mem p

structure Saved {w : Window} (d : Deep w 248) (x : State) (m : Ram) : Prop where
  frame : Stacked w x m
  bp : d.window.word m (w.sp-16) = (x.reg .rbp).toNat
  base : d.window.word m (w.sp-24) = (x.reg .r15).toNat
  limit : d.window.word m (w.sp-32) = (x.reg .r14).toNat

theorem Stacked.put (h : Stacked w x m) (d : Deep w 248) (ha : Cell w a) (v : Nat) :
    Stacked w x (d.window.put m a v) := by
  intro p hp
  exact (encode_frame _ _ _ _ (fun hit => hp (d.confined ha hit))).trans (h p hp)

/-- Aligned relative to one another only, not to physical addresses. -/
theorem cells (d : Deep w 248) : Cell w (w.sp-16) ∧ Cell w (w.sp-24) ∧ Cell w (w.sp-32) := by
  have := d.space; unfold Cell; omega

theorem Saved.put (h : Saved d x m) (ha : Cell w a) (below : a+8 ≤ w.sp-32) (v : Nat) :
    Saved d x (d.window.put m a v) := by
  obtain ⟨bp,base,limit⟩ := cells d
  exact ⟨h.frame.put d ha v,(d.other ha bp (.inl (by omega)) m v).trans h.bp,
    (d.other ha base (.inl (by omega)) m v).trans h.base,
    (d.other ha limit (.inl below) m v).trans h.limit⟩

/-- State obtained by a successful stack store at the decremented RSP. -/
def pushed (d : Deep w 248) (x : State) (a : Nat) (v : UInt64) : State :=
  {x.set .rsp (UInt64.ofNat a) with mem := d.window.put x.mem a v.toNat}

theorem pushed_sp (d : Deep w 248) (ha : Cell w a) (x : State) (v : UInt64) :
    ((pushed d x a v).reg .rsp).toNat = a := by
  have := w.canonical
  unfold Cell at ha
  exact Nat.mod_eq_of_lt (by omega : a < 2^64)

theorem do_push (d : Deep w 248) (ha : Cell w a) (sp : (x.reg .rsp).toNat = a+8) (v : UInt64) :
    push w.env x v = some (pushed d x a v) := by
  have le : (8 : UInt64) ≤ x.reg .rsp := by change 8 ≤ (x.reg .rsp).toNat; omega
  have loc : (x.reg .rsp - 8).toNat = a := by
    rw [UInt64.toNat_sub_of_le _ _ le,sp]; exact Nat.add_sub_cancel ..
  have eq : x.reg .rsp - 8 = UInt64.ofNat a := by rw [← loc,UInt64.ofNat_toNat]
  unfold push
  dsimp only
  rw [loc,d.store ha,eq]; rfl

private theorem push_reg {pc len : Nat} {r : SysVLeaf.Gpr} (ok : verify bs = true)
    (d : Deep w 248) (atPC : code.lookup pc = some (.push r,len)) (ha : Cell w a)
    (sp : (x.reg .rsp).toNat = a+8) : Steps bs w.env pc x (pc+len) (pushed d x a (x.reg r)) 1 := by
  apply one ok atPC
  rw [tick,do_push d ha sp]; rfl

theorem save (ok : verify bs = true) (d : Deep w 248) (sp : (x.reg .rsp).toNat = w.sp-8) :
    ∃ y, Steps bs w.env 0x30b x 0x310 y 3 ∧ (y.reg .rsp).toNat = w.sp-32 ∧
      (∀ r, r ≠ .rsp → y.reg r = x.reg r) ∧ y.df = x.df ∧ Saved d x y.mem := by
  obtain ⟨bp,base,limit⟩ := cells d
  have room := d.space
  let u := pushed d x (w.sp-16) (x.reg .rbp)
  let v := pushed d u (w.sp-24) (u.reg .r15)
  let z := pushed d v (w.sp-32) (v.reg .r14)
  have p : Steps bs w.env 0x30b x 0x30c u 1 :=
    push_reg (len := 1) (r := .rbp) ok d rfl bp (by omega)
  have here : (u.reg .rsp).toNat = w.sp-16 := pushed_sp d bp _ _
  have q : Steps bs w.env 0x30c u 0x30e v 1 :=
    push_reg (len := 2) (r := .r15) ok d rfl base (by omega)
  have there : (v.reg .rsp).toNat = w.sp-24 := pushed_sp d base _ _
  have s : Steps bs w.env 0x30e v 0x310 z 1 :=
    push_reg (len := 2) (r := .r14) ok d rfl limit (by omega)
  refine ⟨z,p.trans (q.trans s),pushed_sp d limit _ _,?_,rfl,?_,?_,?_,?_⟩
  · intro r ne
    simp only [z,v,u,pushed,State.set,ite_eq_right ne]
  · have h : Stacked w x x.mem := fun _ _ => rfl
    exact ((h.put d bp _).put d base _).put d limit _
  · exact (d.other limit bp (.inl (by omega)) v.mem _).trans
      ((d.other base bp (.inl (by omega)) u.mem _).trans (d.read_put bp _ (x.reg .rbp)))
  · exact (d.other limit base (.inl (by omega)) v.mem _).trans (d.read_put base _ (x.reg .r15))
  · exact d.read_put limit _ (x.reg .r14)

end FormLang.Stage2.HostPort.Invoke
