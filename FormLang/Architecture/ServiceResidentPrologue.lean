import FormLang.Architecture.ServiceResidentBootBank
import FormLang.Architecture.ServiceResidentReturn
import FormLang.Architecture.ServiceResidentRingCode

/-! The checked resident_main CALL and the six saved words in its long-lived
frame. The header projection and these stores occupy disjoint locations.
The register values refer to the controller's caller, not firmware entry.
We project memory effects on the successful path through READY. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prologue
open Backend.X64

/-- RBP is saved earlier, before the account loop. The other five saves
occur immediately before entering the first mask-read loop. -/
def code (b : ByteArray) : Bool :=
  b.extract 0x182bb 0x182c0 == (⟨#[0x48,0x89,0x6c,0x24,0x60]⟩ : ByteArray) &&
  b.extract 0x183f4 0x1841b == (⟨#[0x4c,0x89,0x6c,0x24,0x70,0x4c,0x89,0x74,0x24,0x78,
    0x48,0x89,0x5c,0x24,0x58,0xbb,0xfd,3,0,0,0x4c,0x89,0x64,0x24,0x68,
    0x41,0xbc,0xf8,3,0,0,0x4c,0x89,0xbc,0x24,0x80,0,0,0]⟩ : ByteArray)

theorem checked : code resident := by
  simp only [code,Bool.and_eq_true,checked_slice]
  decide +kernel

def top (x : XSt) := x.set RSP 0x11b020

def spills (x : XSt) : XSt :=
  let w := fun reg => x.r reg % W64
  let sp := x.r RSP
  let y := (x.setM (sp+0x60) (w 5)).setM (sp+0x70) (w 13)
  let y := (y.setM (sp+0x78) (w 14)).setM (sp+0x58) (w 3)
  (y.setM (sp+0x68) (w 12)).setM (sp+0x80) (w 15)

def save (x : XSt) : XSt :=
  spills {x with m := {x.m with mem := Return.callMem (top x)}}

structure Saved (x y : XSt) : Prop where
  ra : y.m.mem 0x11b018 = 0x1003da
  rbx : y.m.mem 0x11afe8 = x.r 3 % W64
  rbp : y.m.mem 0x11aff0 = x.r 5 % W64
  r12 : y.m.mem 0x11aff8 = x.r 12 % W64
  r13 : y.m.mem 0x11b000 = x.r 13 % W64
  r14 : y.m.mem 0x11b008 = x.r 14 % W64
  r15 : y.m.mem 0x11b010 = x.r 15 % W64

theorem Saved.transport {x y z : XSt} (s : Saved x y)
    (eq : ∀ a, 0x11afe8 ≤ a → a ≤ 0x11b018 → z.m.mem a = y.m.mem a) : Saved x z :=
  ⟨(eq _ (by decide) (by decide)).trans s.ra,(eq _ (by decide) (by decide)).trans s.rbx,
   (eq _ (by decide) (by decide)).trans s.rbp,(eq _ (by decide) (by decide)).trans s.r12,
   (eq _ (by decide) (by decide)).trans s.r13,(eq _ (by decide) (by decide)).trans s.r14,
   (eq _ (by decide) (by decide)).trans s.r15⟩

theorem spills_frame {x : XSt} (sp : x.r RSP = 0x11af90) (a : Nat)
    (ha : a < 0x11afe8 ∨ 0x11b010 < a) : (spills x).m.mem a = x.m.mem a := by
  have off (d : Nat) (lo : 0x58 ≤ d) (hi : d ≤ 0x80) (m : Nat → Nat) (w : Nat) :
      X86.upd m (0x11af90+d) w a = m a := ite_eq_right (by omega)
  simp only [spills,setM_mem,sp]
  rw [off _ (by decide) (by decide), off _ (by decide) (by decide),
    off _ (by decide) (by decide), off _ (by decide) (by decide),
    off _ (by decide) (by decide), off _ (by decide) (by decide)]

theorem spills_congr {x y : XSt} (regs : x.r = y.r) (a : Nat)
    (ha : x.m.mem a = y.m.mem a) : (spills x).m.mem a = (spills y).m.mem a := by
  simp only [spills,setM_mem,X86.upd,regs,ha]

theorem frame {x : XSt} (sp : x.r RSP = 0x11af90) (a : Nat)
    (away : a < 0x11afe8 ∨ 0x11b018 < a) : (save x).m.mem a = x.m.mem a := by
  have call := Return.call (x := top x) rfl
  unfold save
  refine (spills_frame ?_ a (by omega)).trans ?_
  · exact sp
  exact call.2.2.2 a (by omega)

theorem installed (x : XSt) (h : Sys.KResident.Header) :
    code resident ∧ Return.code resident ∧ ServiceResidentImage.target resident 0x1003d5 = some 0x11e160 ∧
    Scheduler.callerSP resident = (BootBank.start x h).r RSP ∧
    Saved x (save (BootBank.start x h)) := by
  have call := Return.call (x := top (BootBank.start x h)) rfl
  refine ⟨checked,call.1,call.2.1,Scheduler.linked.stack,?_⟩
  suffices ∀ y : XSt, y.r RSP = 0x11af90 → y.m.mem 0x11b018 = 0x1003da →
      y.r = (BootBank.start x h).r → Saved x (spills y) from
    this {BootBank.start x h with m := {(BootBank.start x h).m with
      mem := Return.callMem (top (BootBank.start x h))}} rfl call.2.2.1 rfl
  intro y sp ra regs
  constructor <;> simp only [spills,setM_mem,sp,regs] <;> first | exact ra | rfl

#print axioms spills_frame
#print axioms spills_congr
#print axioms frame
#print axioms installed
end FormLang.Architecture.ServiceResidentWitnessElf.Prologue