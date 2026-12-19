import FormLang.Machine.KernelLink
import FormLang.Machine.StringABI

/-! The primitive interface is a machine projection. Split off the device
choices (CPUID, sampling, cache invalidation and reserved FP bytes) from
persistent CPU state. Keep changes to stack RAM, including scratch left by
POP, even when the high-level caller discards the result. No fairness,
randomness, wall time, successful wake or I/O acknowledgement is inferred. -/
namespace FormLang.Machine.Ports
open Proc Primitives

structure Bank where
  msr : Word → Word
  cr2 : Word
  cr3 : Word
  cached : Word → Bool
  fp : RawControl.FP
  bx : Word

structure Input where
  tsc : Word
  keep : Word → Bool
  ecx : UInt32
  rnd : RawEntropy.CPU
  rtc : UInt8
  other : RAM

inductive Event where
  | out (trace : List RawConsole.Event)
  | clock (value : Word)
  | random (ecx : UInt32) (count : Word) (result : RawEntropy.Result)
  | cmos (selector value : UInt8)
  | tick

inductive Action where
  | ret (ax : Option Word)
  | enter (addr : Word)
  | idle
  | stop

structure Effect where
  bank : Bank
  mem : RAM
  action : Action
  events : List Event := []

def Bank.core (b : Bank) (di : Word) : RawControl.Core :=
  ⟨b.msr,b.cr2,b.cr3,b.cached,0,0,0,di⟩

def Bank.update (b : Bank) (s : RawControl.Core) :=
  { b with msr := s.msr, cr2 := s.cr2, cr3 := s.cr3, cached := s.cached }

def control (b : Bank) (i : Input) (m : RAM) (di : Word) : RawControl.Block → Effect
  | .idle => ⟨b,m,.idle,[]⟩
  | .setGS => ⟨b.update (RawControl.setBase (b.core di) true),m,.ret none,[]⟩
  | .setFS => ⟨b.update (RawControl.setBase (b.core di) false),m,.ret none,[]⟩
  | .getGS => ⟨b,m,.ret (some (RawControl.getBase (b.core 0) true).ax),[]⟩
  | .getFS => ⟨b,m,.ret (some (RawControl.getBase (b.core 0) false).ax),[]⟩
  | .clock => ⟨b,m,.ret (some (RawControl.joinTail (RawControl.splitRead (b.core 0) i.tsc)).ax),[.clock i.tsc]⟩
  | .fault => ⟨b,m,.ret (some (RawControl.fault (b.core 0)).ax),[]⟩
  | .root => ⟨b,m,.ret (some (RawControl.root (b.core 0)).ax),[]⟩
  | .invalidate => ⟨b.update (RawControl.invalidate (b.core di) i.keep),m,.ret none,[]⟩
  | .flush => ⟨b.update (RawControl.flush (b.core 0)),m,.ret none,[]⟩
  | .switchRoot => ⟨b.update (RawControl.switchRoot (b.core di)),m,.ret none,[]⟩
  | .save => ⟨b,RawControl.save m di b.fp i.other,.ret none,[]⟩
  | .load => ⟨{b with fp := RawControl.load m di},m,.ret none,[]⟩
  | .writeBase | .join => ⟨b,m,.stop,[]⟩ -- internal tails: never registered

def returns : Primitives.Op → Bool
  | .memory .kPrefix | .memory .kVacant | .entropy | .wall => true
  | .control .getGS | .control .getFS | .control .clock | .control .fault | .control .root => true
  | _ => false

def cmos : RawEntropy.RTC UInt8 := ⟨fun v _ _ => v,fun v _ => (v,v)⟩

def eval (b : Bank) (i : Input) (t : CPU) : Primitives.Op → Effect
  | .enter => ⟨b,t.f.mem,.enter (t.r .di),[]⟩
  | .memory h =>
    let u := RawMemory.body t h
    ⟨b,u.f.mem,.ret (if returns (.memory h) then some (u.r .ax) else none),[]⟩
  | .putByte => ⟨b,t.f.mem,.ret none,[.out (RawConsole.trace t.f.mem t.r RawConsole.putByte)]⟩
  | .burst => ⟨b,t.f.mem,.ret none,[.out (RawConsole.trace t.f.mem t.r RawConsole.burstBytes)]⟩
  | .debug => ⟨b,t.f.mem,.ret none,[.out (RawConsole.trace t.f.mem t.r RawConsole.debugBytes)]⟩
  | .halt => ⟨b,t.f.mem,.stop,[.out (RawConsole.trace t.f.mem t.r RawConsole.kHalt)]⟩
  | .control a => control b i t.f.mem (t.r .di) a
  | .entropy =>
    let d := t.r .di
    let n := t.r .si
    let z := RawEntropy.getEntropy i.ecx i.rnd n
    ⟨b,RawEntropy.memory t.f.mem t.f.sp b.bx d n i.ecx i.rnd,.ret (some z.ax),
      if n = 0 then [] else [.random i.ecx n z]⟩
  | .wall => ⟨b,t.f.mem,.ret (some (RawEntropy.wallRead cmos i.rtc (t.r .di)).1),
      [.cmos (t.r .di).toUInt8 i.rtc]⟩

/-- A positive length is part of kPrefix's declared interface: with no
SCASQ iteration, JE would instead depend on the previous instruction. -/
def Requires (o : Primitives.Op) (r : Regs) : Prop := o = .memory .kPrefix → 0 < (r .si).toNat

def Inputs (o : Primitives.Op) (t u : CPU) : Prop :=
  t.f = u.f ∧ ∀ r ∈ args.take o.arity, t.r r = u.r r

theorem coupled (b : Bank) (i : Input) {o : Primitives.Op} {t u : CPU}
    (ok : Inputs o t u) (flags : o = .memory .kPrefix → (t.r .si).toNat = 0 → t.zf = u.zf) :
    eval b i t o = eval b i u o := by
  have f := ok.1
  cases o with
  | memory h =>
    have a : StringABI.Inputs t u h := ok
    have d := StringABI.frame_eq a
    simp only [eval,d]
    by_cases w : returns (.memory h) = true
    · have eq := StringABI.ax_eq a (by rintro rfl; contradiction) (by rintro rfl; exact flags rfl)
      rw [eq]
    · rw [ite_eq_right w, ite_eq_right w]
  | control a =>
    simp only [eval,f]
    cases a <;> first | rfl | rw [ok.2 .di (by decide)]
  | debug =>
    simp only [eval,RawConsole.debug_result,f,ok.2 .di (by decide),ok.2 .si (by decide),
      ok.2 .dx (by decide)]
  | entropy => simp only [eval,f,ok.2 .di (by decide),ok.2 .si (by decide)]
  | _ => simp only [eval,RawConsole.put_result,RawConsole.burst_result,RawConsole.halt_result,
        f,ok.2 .di (by decide)]

theorem independent (b : Bank) (i : Input) {o : Primitives.Op} {t u : CPU}
    (ok : Inputs o t u) (valid : Requires o u.r) : eval b i t o = eval b i u o := by
  refine coupled b i ok ?_
  rintro rfl zero
  have p := valid rfl
  rw [← ok.2 .si (by decide)] at p
  omega

def Visible (o : Primitives.Op) (x : Out) :=
  ∀ r ∈ args.take o.arity, ∃ w, x.outputs.lookup r = some w

def canonical (x : Out) : CPU := ⟨x.frame,Observable.regs x,false,true⟩

private theorem listed {xs : List (Reg × Word)} {r : Reg} {w : Word}
    (e : xs.lookup r = some w) : (r,w) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    by_cases q : r = k
    · subst k; simp at e; simp [e]
    exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr q] using e))

theorem inputs {p : Nat × CPU} {x : Out} {o : Primitives.Op} (a : Agrees p x)
    (v : Visible o x) : Inputs o p.2 (canonical x) := by
  refine ⟨a.2.1,fun r h => ?_⟩
  obtain ⟨w,e⟩ := v r h
  rw [a.2.2 _ _ (listed e)]
  simp [canonical,Observable.regs,e]

end FormLang.Machine.Ports
