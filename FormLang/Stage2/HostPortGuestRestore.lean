import FormLang.Stage2.HostPortGuestReturn

/-! Run the checked `invoke` epilogue from the guest RET's real target.
ADD frees the register bank. Three POPs load from the same stack and
restore the host ABI before the service RET at 0x348. -/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open Hardware.SysVLeaf (Gpr)
open LinuxExec (State returnIP)
open LinuxSeed (verify)
open Deep (Cell)

variable {bs : Bytes} {w : Window} {x b y : State} {d : Deep w 248}

private def popped (b : State) (r : Gpr) (v : UInt64) := (b.set .rsp (b.reg .rsp + 8)).set r v

private theorem pop_reg {pc len a : Nat} {r : Gpr} {v : UInt64} (ok : verify bs = true)
    (d : Deep w 248) (atPC : code.lookup pc = some (.pop r,len)) (ha : Cell w a)
    (sp : (b.reg .rsp).toNat = a) (value : d.window.word b.mem a = v.toNat) :
    Steps bs w.env pc b (pc+len) (popped b r v) 1 := by
  apply one ok atPC
  rw [tick,sp,d.load ha,value]
  simp only [Except.toOption,Bind.bind,Option.bind,UInt64.ofNat_toNat]; rfl

private theorem popped_sp {a : Nat} {r : Gpr} (ne : r ≠ .rsp) (v : UInt64)
    (ha : Cell w a) (sp : (b.reg .rsp).toNat = a) :
    ((popped b r v).reg .rsp).toNat = a+8 := by
  have := w.canonical
  unfold Cell at ha
  rw [show (popped b r v).reg .rsp = b.reg .rsp + 8 from ite_eq_right (Ne.symm ne),
    UInt64.toNat_add,sp]
  exact Nat.mod_eq_of_lt (by omega : a+8 < 2^64)

structure Restored (w : Window) (x b y : State) : Prop where
  mem : y.mem = b.mem
  keep : ∀ r, Live r → y.reg r = x.reg r
  sp : (y.reg .rsp).toNat = w.sp-8
  df : y.df = false

theorem Back.restore (h : Back d x b) (ok : verify bs = true) :
    ∃ y, Steps bs w.env returnIP b 0x348 y 4 ∧ Restored w x b y := by
  let u := free b 216
  let v := popped u .r14 (x.reg .r14)
  let z := popped v .r15 (x.reg .r15)
  let y := popped z .rbp (x.reg .rbp)
  have room := d.space
  have cap := w.canonical
  obtain ⟨bp,base,limit⟩ := cells d
  have alloc : Steps bs w.env returnIP b 0x343 u 1 := one (op := .free 216) (len := 7) ok rfl rfl
  have here : (u.reg .rsp).toNat = w.sp-32 := by
    change (b.reg .rsp + 216).toNat = _
    rw [UInt64.toNat_add,h.sp]
    change (w.sp-256+8+216)%2^64 = _; omega
  have l : Steps bs w.env 0x343 u 0x345 v 1 :=
    pop_reg (len := 2) (r := .r14) ok d rfl limit here h.limit
  have middle : (v.reg .rsp).toNat = w.sp-24 :=
    (popped_sp (r := .r14) (by decide) _ limit here).trans (by omega)
  have r : Steps bs w.env 0x345 v 0x347 z 1 :=
    pop_reg (len := 2) (r := .r15) ok d rfl base middle h.base
  have last : (z.reg .rsp).toNat = w.sp-16 :=
    (popped_sp (r := .r15) (by decide) _ base middle).trans (by omega)
  have p : Steps bs w.env 0x347 z 0x348 y 1 :=
    pop_reg (len := 1) (r := .rbp) ok d rfl bp last h.bp
  refine ⟨y,alloc.trans (l.trans (r.trans p)),rfl,?_,?_,h.df⟩
  · intro q live
    rcases live with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h.keep12
    · exact h.keep13
    · rfl
    · rfl
  · exact (popped_sp (r := .rbp) (by decide) _ bp last).trans (by omega)

end FormLang.Stage2.HostPort.Invoke
