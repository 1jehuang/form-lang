import FormLang.Backend.X64Abi
import FormLang.Stage2.HostPortGuestBranch
import FormLang.Stage2.HostPortRawABI
import FormLang.Stage2.HostPortAction
import FormLang.Stage2.HostedFilePort

/-!
# Physical command-4 handoff

The shared dispatcher and these MOVs use the decoder of `portImage bs`,
not an assumed list of instructions at the command entry. Their states
are precisely the `LinuxExec.State` reached by the caller. As on the
scalar path, a qword operation requires all eight translated RAM bytes.
There is no cache or identity-mapping hypothesis.
-/
namespace FormLang.Stage2.HostPort.Raw
open Artifact (Bytes)
open Backend.X64 (gnum)
open Hardware MemoryAccess
open SysVLeaf (Gpr)
open LinuxSeed (verify)
open LinuxExec (State)
open Dispatch (fetch fetched)
open SimdGuest.Host (lower)

def address (x : State) (base : Gpr) (disp : Nat) := ((x.reg base).toNat + disp) % 2^64

/-- Intel SDM 253665-086US, Vol. 2, MOV. The admitted forms are MOV
r32,imm32 (zero extending), MOV r64,[base+disp] and the reverse. The
last two use only the decoder's nonnegative displacements. -/
inductive Moves (bs : Bytes) (e : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc x} : Moves bs e pc x pc x 0
  | imm {pc x dst v stop z n} : fetch bs pc = some (.mov (gnum dst) v,5) →
      Moves bs e (pc+5) (x.set dst (UInt64.ofNat (v % 2^32))) stop z n →
      Moves bs e pc x stop z (n+1)
  | load {pc x dst base disp len v stop z n} :
      fetch bs pc = some (.load (gnum dst) (gnum base) disp,len) →
      MemoryAccess.load e x.mem (address x base disp) 8 = .ok v →
      Moves bs e (pc+len) (x.set dst (UInt64.ofNat v)) stop z n → Moves bs e pc x stop z (n+1)
  | store {pc x base disp src len m stop z n} :
      fetch bs pc = some (.store (gnum base) disp (gnum src),len) →
      MemoryAccess.store e x.mem (address x base disp) 8 (x.reg src).toNat = .ok m →
      Moves bs e (pc+len) {x with mem := m} stop z n → Moves bs e pc x stop z (n+1)

/-- Concrete state at the 0F 05. RBX is the byte pointer, not the word index. -/
def prepared (x : State) (m : HostedFile.Mem) : State :=
  let a := (x.setFlags false true).set .rbx (UInt64.ofNat (lower 9980))
  let b := a.set .rax (UInt64.ofNat (m 9980))
  let c := b.set .rdi (UInt64.ofNat (m 9981))
  let d := c.set .rsi (UInt64.ofNat (m 9982))
  let e := d.set .rdx (UInt64.ofNat (m 9983))
  let f := e.set .r10 (UInt64.ofNat (m 9984))
  let g := f.set .r8 (UInt64.ofNat (m 9985))
  g.set .r9 (UInt64.ofNat (m 9986))

theorem prepared_live {q : Gpr} (x : State) (m : HostedFile.Mem) (h : Live q) :
    (prepared x m).reg q = x.reg q := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

structure Handoff (bs : Bytes) (w : Window) (x : State) (m : HostedFile.Mem) : Prop where
  dispatch : Dispatch.Steps bs 0x180 x 0x2c9 (x.setFlags false true) 6
  moves : Moves bs w.env 0x2c9 (x.setFlags false true) 0x2e9 (prepared x m) 8
  syscall : LinuxExec.fetch bs 0x2e9 = some .syscall
  input : args (prepared x m) = HostedFile.call m

variable {bs : Bytes} {w : Window} {x : State} {ev : Event} {ip : Nat}

private theorem setup (req : Request bs w ev ip x) (ok : verify bs = true) :
    Moves bs w.env 0x2c9 (x.setFlags false true) 0x2e9 (prepared x ev.before) 8 := by
  refine .imm (dst := .rbx) (v := 0x100137e0) (fetched ok rfl) ?_
  refine .load (dst := .rax) (base := .rbx) (disp := 0) (len := 3) (fetched ok rfl)
    (req.load (i := 9980) (by decide)) ?_
  refine .load (dst := .rdi) (base := .rbx) (disp := 8) (len := 4) (fetched ok rfl)
    (req.load (i := 9981) (by decide)) ?_
  refine .load (dst := .rsi) (base := .rbx) (disp := 16) (len := 4) (fetched ok rfl)
    (req.load (i := 9982) (by decide)) ?_
  refine .load (dst := .rdx) (base := .rbx) (disp := 24) (len := 4) (fetched ok rfl)
    (req.load (i := 9983) (by decide)) ?_
  refine .load (dst := .r10) (base := .rbx) (disp := 32) (len := 4) (fetched ok rfl)
    (req.load (i := 9984) (by decide)) ?_
  refine .load (dst := .r8) (base := .rbx) (disp := 40) (len := 4) (fetched ok rfl)
    (req.load (i := 9985) (by decide)) ?_
  exact .load (dst := .r9) (base := .rbx) (disp := 48) (len := 4) (fetched ok rfl)
    (req.load (i := 9986) (by decide)) .refl

theorem handoff (req : Request bs w ev ip x) (ok : verify bs = true) (cmd : ev.command = 4) :
    Handoff bs w x ev.before := by
  refine ⟨Dispatch.system ok (req.rdx.trans cmd),setup req ok,fetch_syscall ok (by decide),?_⟩
  have word (i : Nat) (hi : i < LinuxSeed.hostWords) :
      (UInt64.ofNat (ev.before i)).toNat = ev.before i := Nat.mod_eq_of_lt (req.ram.bounded i hi)
  let reg (i : Nat) := (UInt64.ofNat (ev.before i)).toNat
  change (⟨reg 9980,reg 9981,reg 9982,reg 9983,reg 9984,reg 9985,reg 9986⟩ : LinuxPort.Call) = _
  unfold reg
  rw [word 9980 (by decide),word 9981 (by decide),word 9982 (by decide),word 9983 (by decide),
    word 9984 (by decide),word 9985 (by decide),word 9986 (by decide)]
  rfl

end FormLang.Stage2.HostPort.Raw
