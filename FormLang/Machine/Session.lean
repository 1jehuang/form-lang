import FormLang.Machine.Step
import FormLang.Machine.SessionReset
import FormLang.Machine.GuardSite
import FormLang.Machine.GuardPorts
import FormLang.Machine.GuardEnter

/-! Uniprocessor interleaving at statement, primitive and user boundaries.
    User code is external: it can depend on the full output state, write
    bytes and reenter via any user vector or SYSCALL. Returning none can
    model an interval with no delivery. A terminal wait models HLT with
    no eventual interrupt; a finite wait uses Sample.wake = true. -/
namespace FormLang.Machine.Session
open Proc Spine Supervisor

structure State (α : Type) where
  out : Output α
  top : Nat
  saved : TrapReturn.Saved

structure Link (f : File) (k : Kernel.Image) (sz : Sizes) (before : BootPages.RAM)
    (s : State Out) (t : State Native) : Prop where
  ceiling : Ceiling s.top
  top : s.top = t.top
  saved : s.saved = t.saved
  pair : SameOutput f k sz s.top s.out t.out
  gates : Guard.Keep (BootRAM.pushed f before) (Guard.mem s.out.next)

abbrev Bytes := List (Word × UInt8)

def store (w : Word × UInt8) (m : RAM) : RAM := fun a => if a = w.1 then w.2 else m a

def update (ws : Bytes) (m : RAM) := ws.foldl (fun n w => store w n) m

def Apart (f : File) (ws : Bytes) :=
  ∀ w ∈ ws, ¬Guard.desc w.1 ∧ (w.1.toNat < 0x100000 ∨ (text f).limit ≤ w.1.toNat)

structure Request where
  writes : Bytes
  arrival : UserEntry.Arrival
  fp : RawControl.FP
  fault : Word

structure Input where
  sample : Sample
  user : TrapReturn.User → RAM → Ports.Bank → Option Request

def regs : UserEntry.Arrival → TrapStart.GPR
  | .syscall _ fl r => fun i => if i = .r11 then fl else r i
  | .vector _ _ _ _ _ r => r

def visible : Reg → TrapReturn.Reg
  | .ax => .rax | .di => .rdi | .si => .rsi | .dx => .rdx | .cx => .rcx | .r8 => .r8 | .r9 => .r9

def pending (r : Request) (m : RAM) := update r.writes m

def atTrap (r : Request) (m : RAM) : CPU :=
  let g := regs r.arrival
  ⟨⟨UserEntry.ram r.arrival (pending r m), UInt64.ofBitVec (g .rbp), 0x16d000⟩,
    fun q => UInt64.ofBitVec (g (visible q)), false, false⟩

def returned (r : Request) (b : Ports.Bank) : Ports.Bank :=
  { b with cr2 := r.fault, bx := UInt64.ofBitVec (regs r.arrival .rbx), fp := r.fp }

def acknowledge : Option (Nat × Nat) → List Ports.Event
  | none => []
  | some (p,v) => [.out [.byte p.toUInt8 v.toUInt8]]

def resume (k : Kernel.Image) (r : Request) (m : RAM) (b : Ports.Bank) : State Out :=
  let a := r.arrival
  let t := atTrap r m
  let x := SessionTrap.initial k t.f.mem (UserEntry.words a) t.f.bp
  let ack := if UserEntry.event a = 32 then some (32,32) else none
  ⟨⟨.inside x, returned r b, acknowledge ack⟩,0x16cf50,
    TrapReturn.snapshot (TrapStart.view (UserEntry.words a))⟩

def incoming (f : File) (m : RAM) (ticks : TrapReturn.W) : UserEntry.Arrival → Option TrapStart.Exit
  | .vector j err ip fl sp g => UserEntry.gated m f j err ip fl sp g ticks
  | .syscall sp fl g => some (TrapStart.route (TrapStart.bootSys sp fl g) ticks)

def deliver (f : File) (r : Request) (m : RAM) (b : Ports.Bank) : Option (State Native) := do
  let n := pending r m
  let a ← incoming f n (readLE n TimerWake.tick 8).toBitVec r.arrival
  guard (a.pc = 0x10048d)
  let (pc,t) ← BootLong.trap f (PackedTrap.prepare (atTrap r m) 0x16cf50 a.stack)
  return ⟨⟨.inside (pc.toNat,t),returned r b,acknowledge a.portWrite⟩,0x16cf50,
    TrapReturn.snapshot (PackedTrap.view t.f.mem 0x16cf50)⟩

def quiet {α} (s : State α) := {s with out := {s.out with events := []}}

def advance (k : Kernel.Image) (e : Input) (s : State Out) : State Out :=
  match s.out.next with
  | .inside x => {s with out := source k e.sample s.out.bank x}
  | .outside (.user u) m =>
    match e.user u m s.out.bank with
    | some r => resume k r m s.out.bank
    | none => quiet s
  | .outside _ _ => quiet s

def perform (f : File) (k : Kernel.Image) (e : Input) (t : State Native) : Option (State Native) :=
  match t.out.next with
  | .inside p => some {t with out := target f k t.saved e.sample t.out.bank p}
  | .outside (.user u) m =>
    match e.user u m t.out.bank with
    | some r => deliver f r m t.out.bank
    | none => some (quiet t)
  | .outside _ _ => some (quiet t)

/-- These address exclusions apply to the source step only. They do not
    assert control-flow integrity, preservation of memory, target progress,
    valid system call results, or any property of the next state. -/
def Allowed (f : File) (k : Kernel.Image) (s : State Out) (e : Input) : Prop :=
  match s.out.next with
  | .inside x => Defined f k s.top x ∧ Guard.Here k x
  | .outside (.user u) m => ∀ r, e.user u m s.out.bank = some r → Apart f r.writes
  | .outside _ _ => True

end FormLang.Machine.Session
