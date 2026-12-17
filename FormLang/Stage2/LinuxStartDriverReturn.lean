import FormLang.Stage2.LinuxStartDriverStart
import FormLang.Stage2.HostPortNestedIsolation
import FormLang.Stage2.HostPortGuestRestore
import FormLang.Stage2.HostPortRealized
import FormLang.Stage2.HostPortPackMemory

/-!
# Return from slot 22 to the CLI exit request

The driver runs from the state reached by the actual indirect CALL. Its
trace and physical return are explicit obligations. The outer return word
is protected even from deeper private writes, not an assumed RET target.
As in `LinuxExec`, ordinary near RET excludes CET and SYSCALL is a boundary.
No kernel behavior or service implementation is inferred here.
-/
namespace FormLang.Stage2.LinuxStart.Driver
open Artifact (Bytes)
open Hardware MemoryAccess HostPort
open LinuxExec (State returnIP)
open LinuxSeed (imageBase hostBase)
open SimdGuest.Host (lower)

variable {bs : Bytes} {w : Window} {d : Deep w 256} {pc n : Nat} {x a b y z : State}
  {out : NamedScalar.State n} {service : Service} {body : Implementation} {es : List Event}

/-- Recover the private ABI using `Entered` only. This caller entered
`invoke` directly, so it has no dispatch request or command-page test. -/
private theorem back (h : Nested.Entered d x a) (iso : Nested.Isolated w)
    (ret : Returned d.host a out b) : Invoke.Back d.frame x b := by
  obtain ⟨bp,base,limit⟩ := Invoke.cells d.frame
  have same {i} (hi : Deep.Cell w i) (lo : w.sp-32 ≤ i) :
      d.frame.window.word b.mem i = d.frame.window.word a.mem i :=
    d.frame.equal fun _ hit => ret.frame _ (iso.saved d hi lo hit)
  refine ⟨?_,ret.df,(same bp (by omega)).trans h.saved.bp,
    (same base (by omega)).trans h.saved.base,(same limit (Nat.le_refl _)).trans h.saved.limit,
    (ret.keep .r12 (.inr (.inl rfl))).trans h.keep12,
    (ret.keep .r13 (.inr (.inr (.inl rfl)))).trans h.keep13⟩
  have := w.canonical
  rw [ret.sp,UInt64.toNat_add,h.entry.sp,d.host_sp]
  exact Nat.mod_eq_of_lt (by omega : w.sp-256+8 < 2^64)

/-- Protect each of the eight translated bytes written at 0x15f, first
through the prologue and then through the actual returning driver. -/
private theorem Start.preserved (h : Start bs d x pc a) (iso : Nested.Isolated w)
    (ret : Returned d.host a out b) : w.word b.mem (w.sp-8) = imageBase+0x164 := by
  refine (word_eq (w := w) ?_).trans h.resume
  intro p hp
  have ram : OffRAM w p := fun i hi hit => h.outer.ram i hi p hit hp
  have fixed : ¬Private w p := fun priv => priv.2.2.1 hp
  exact (ret.frame p (iso.outside d ram fixed)).trans (h.saved.frame p (fun both => fixed both.1))

private theorem Start.ret (h : Start bs d x pc a) (iso : Nested.Isolated w)
    (ret : Returned d.host a out b) (post : Invoke.Restored w (called w x) b y) :
    LinuxExec.Steps bs w.env 0x348 y 0x164 (pop y) 1 := by
  have read : load w.env y.mem (y.reg .rsp).toNat 8 = .ok (imageBase+0x164) := by
    rw [post.sp,post.mem,load,h.outer.read,← h.preserved iso ret]; rfl
  have finish : SysVLeaf.finish (y.sys 0x348) (y.reg .rax) (UInt64.ofNat (imageBase+0x164)) =
      (pop y).sys 0x164 := by
    unfold SysVLeaf.finish State.sys
    congr 1
    funext r; cases r <;> rfl
  have step : X86Leaf.returnValue w.env y.mem (y.sys 0x348) (y.reg .rax) =
      .ok ((pop y).sys 0x164) := by
    rw [← finish,X86Leaf.returnValue]
    change load w.env y.mem ((y.sys 0x348).reg .rsp).toNat 8 = _ at read
    rw [read]; rfl
  have rip : (UInt64.ofNat (imageBase+0x164)).toNat = imageBase+0x164 := by decide
  apply (pins h.verified).ret.one
  simp only [LinuxExec.tick,step]
  simp only [Except.toOption,Bind.bind,Option.bind,State.sys,rip,
    Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
  rfl

/-- The four-byte MOV reads the low half of word 64. It does not require
that the upper half is zero, or that the translation is contiguous. -/
private theorem read_status {data : Nat → Nat} (pin : Pins bs)
    (base : (x.reg .r15).toNat = hostBase) (ram : Mapped w x.mem data) :
    Move bs w.env 0x164 x 0x16b (x.set .rdi (UInt64.ofNat (data 64 % 2^32))) := by
  have low := Pack.load_field w x.mem (i := 64) (j := 0) (k := 4) (by decide) (by decide) (by decide)
  rw [ram 64 (by decide),Isa.getB,Nat.pow_zero,Nat.div_one] at low
  refine ⟨_,pin.read,?_⟩
  simp only [move,base]
  change (load w.env x.mem (lower 64+0) 4).toOption.map _ = _
  rw [low]; rfl

/-- The actual syscall number and zero-extended argument, not a claim
about process termination or an OS-observed wait status. -/
def Exit (bs : Bytes) (z : State) (status : Nat) : Prop :=
  LinuxExec.fetch bs 0x177 = some .syscall ∧ z.reg .rax = 60 ∧ (z.reg .rdi).toNat = status % 2^32

structure Run (bs : Bytes) {w : Window} (d : Deep w 256) (x z : State)
    (service : Service) (body : Implementation) (es : List Event) (pc : Nat) (a b : State)
    (out : NamedScalar.State n) : Prop where
  launched : Start bs d x pc a
  interior : Realized bs d.host service body [] pc a returnIP b es
  returned : Returned d.host a out b
  finish : ∃ y t, Invoke.Steps bs w.env returnIP b 0x348 y 4 ∧
    LinuxExec.Steps bs w.env 0x348 y 0x164 (pop y) 1 ∧
    Move bs w.env 0x164 (pop y) 0x16b t ∧ LinuxExec.Steps bs w.env 0x16b t 0x177 z 2
  memory : z.mem = b.mem
  sp : (z.reg .rsp).toNat = w.sp
  exit : Exit bs z (out.mem 64)

theorem Run.mapped (run : Run bs d x z service body es pc a b out) : Mapped w z.mem out.mem := by
  rw [run.memory]; exact d.host_mapped.mp run.returned.ram

/-- Join the launch, the actual realized trace and its return at the same
physical states. Only the word read from the final RAM determines RDI. -/
theorem Start.complete (h : Start bs d x pc a) (iso : Nested.Isolated w)
    (run : Realized bs d.host service body [] pc a returnIP b es)
    (ret : Returned d.host a out b) : ∃ z, Run bs d x z service body es pc a b out := by
  obtain ⟨y,restore,post⟩ := (back h.toEntered iso ret).restore h.verified
  have pin := pins h.verified
  have base : ((pop y).reg .r15).toNat = hostBase := by
    change (y.reg .r15).toNat = _
    rw [post.keep .r15 (by simp [Live])]; exact h.base
  have ram : Mapped w (pop y).mem out.mem := by
    change Mapped w y.mem _
    rw [post.mem]; exact d.host_mapped.mp ret.ram
  let t := (pop y).set .rdi (UInt64.ofNat (out.mem 64 % 2^32))
  have skip : LinuxExec.Steps bs w.env 0x16b t 0x172 t 1 := pin.skip.one rfl
  refine ⟨t.set .rax 60,h,run,ret,⟨y,t,restore,h.ret iso ret post,read_status pin base ram,
    skip.trans (pin.exit.one rfl)⟩,post.mem,?_,pin.exit.tail.head,rfl,?_⟩
  · change (y.reg .rsp + 8).toNat = w.sp
    have := w.canonical
    have room := h.outer.room
    unfold hostBase LinuxSeed.hostWords at room
    rw [UInt64.toNat_add,post.sp]
    change (w.sp-8+8)%2^64 = w.sp
    omega
  · exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^32)) (by decide : 2^32 < 2^64))

end FormLang.Stage2.LinuxStart.Driver
