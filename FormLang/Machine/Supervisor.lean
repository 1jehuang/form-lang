import FormLang.Machine.Spine
import FormLang.Machine.TrapFrame
import FormLang.Machine.PortEffects

/-! Observation boundary for a uniprocessor. Source transitions use resolved
statements and ABI-visible results. The target fetches from the changing
byte RAM, at instruction counts determined by the certified cutpoints.
The fixed privileged blocks have their separately checked projections.
I/O and asynchronous choices come from the environment, not a scheduler
oracle. No fairness or eventual HLT wake is assumed. -/
namespace FormLang.Machine.Supervisor
open Proc GateOrigins Spine
open Ports (Bank Event)
open TrapReturn (Saved User)

abbrev Native := Nat × CPU

inductive End where
  | user (u : User)
  | halt | waitIRQ
  | divide (pc : Nat)
  | missing (pc : Nat)

inductive Node (α : Type) where
  | inside (p : α)
  | outside (exit : End) (mem : RAM)

structure Output (α : Type) where
  next : Node α
  bank : Bank
  events : List Event := []

/-- Unspecified volatile registers after a port are arbitrary. The
scheduler-visible value, when present, replaces AX. IRQ scratch is the
interrupted GPR/flag snapshot; only saved stack bytes depend on it. -/
structure Sample where
  device : Ports.Input
  volatile : Regs
  cf : Bool
  zf : Bool
  wake : Bool
  snapshot : TrapStart.GPR
  flags : TrapReturn.W

def routes (k : Kernel.Image) : List Route :=
  [.startReturn,.trapReturn] ++ (Primitives.ops k.raw).map Route.port ++ k.sites.map Route.site

def locate (k : Kernel.Image) (p : Nat) :=
  (routes k).find? (fun r => r.pc k.raw == p)

def results : Option Word → List (Reg × Word)
  | none => []
  | some a => [(.ax,a)]

def pop (g : Frame) (v : Option Word) : Out :=
  ⟨(readLE g.mem g.sp 8).toNat, {g with sp := g.sp+8}, results v⟩

def ret (env : Sample) (g : Frame) (v : Option Word) : Native :=
  let t : CPU := ⟨g,env.volatile,env.cf,env.zf⟩
  Ctrl.ret.exec 0 (match v with | some a => t.set .ax a | none => t)

def fatal {α} (m : RAM) (b : Bank) : Output α :=
  ⟨.outside .halt m,b,[.out (RawConsole.trace m (fun _ => 127) RawConsole.kHalt)]⟩

def release (b : Bank) (m : RAM) (a : Word) : Output Out :=
  let v := PackedTrap.view m a
  if v 136 < 0x800000000000 ∧ v 160 < 0x800000000000 then
    ⟨.outside (.user (TrapReturn.expected v)) (ReturnBytes.write m a),b,[]⟩
  else fatal m b

def restore (b : Bank) (s : Saved) (m : RAM) (a : Word) : Output Native :=
  match ReturnBytes.run s m a with
  | (m',some u) => ⟨.outside (.user u) m',b,[]⟩
  | (m',none) => fatal m' b

def idling (k : Kernel.Image) (b : Bank) (e : Sample) (g : Frame) : Output Out :=
  if e.wake then
    let ip := BitVec.ofNat 64 (k.raw.idle+2)
    let m := TimerWake.memory g.mem g.sp e.snapshot ip (e.flags ||| 512)
    ⟨.inside (pop {g with mem := m} none),b,[.tick]⟩
  else ⟨.outside .waitIRQ g.mem,b,[]⟩

def interrupt (k : Kernel.Image) (b : Bank) (e : Sample) (t : CPU) : Output Native :=
  match TimerWake.run k.raw.idle e.wake t.f.mem t.f.sp e.snapshot e.flags with
  | none => ⟨.outside .waitIRQ t.f.mem,b,[]⟩
  | some (m,_,_,_,toPC,sp) =>
    ⟨.inside (toPC.toNat,{t with f := {t.f with mem := m, sp := sp},cf := false,zf := true}),b,[.tick]⟩

def port (k : Kernel.Image) (e : Sample) (g : Frame) (a : Ports.Effect) : Output Out :=
  match a.action with
  | .ret v => ⟨.inside (pop {g with mem := a.mem} v),a.bank,a.events⟩
  | .stop => ⟨.outside .halt a.mem,a.bank,a.events⟩
  | .enter addr => release a.bank a.mem addr
  | .idle => idling k a.bank e {g with mem := a.mem}

def primitive (k : Kernel.Image) (s : Saved) (e : Sample) (t : CPU) (a : Ports.Effect) : Output Native :=
  match a.action with
  | .ret v => ⟨.inside (ret e {t.f with mem := a.mem} v),a.bank,a.events⟩
  | .stop => ⟨.outside .halt a.mem,a.bank,a.events⟩
  | .enter addr => restore a.bank {s with tag := 0} a.mem addr
  | .idle => interrupt k a.bank e {t with f := {t.f with mem := a.mem}}

def sourceAt (k : Kernel.Image) (e : Sample) (b : Bank) (x : Out) : Route → Output Out
  | .site d => match Observable.eval d x with
    | none => ⟨.outside (.divide x.pc) x.frame.mem,b,[]⟩
    | some y => ⟨.inside y,b,[]⟩
  | .port o => port k e x.frame (Ports.eval b e.device (Ports.canonical x) o)
  | .startReturn => fatal x.frame.mem b
  | .trapReturn =>
    if PackedTrap.view x.frame.mem x.frame.sp 144 = 35 then release b x.frame.mem x.frame.sp
    else fatal x.frame.mem b

def targetAt (f : File) (k : Kernel.Image) (s : Saved) (e : Sample) (b : Bank)
    (p : Native) : Route → Output Native
  | .site d => match PhysicalFetch.run f d.cost p.1 p.2 with
    | none => ⟨.outside (.divide p.1) p.2.f.mem,b,[]⟩
    | some u => ⟨.inside u,b,[]⟩
  | .port o => primitive k s e p.2 (Ports.eval b e.device p.2 o)
  | .startReturn => fatal p.2.f.mem b
  | .trapReturn =>
    if PackedTrap.view p.2.f.mem p.2.f.sp 144 = 35 then restore b s p.2.f.mem p.2.f.sp
    else fatal p.2.f.mem b

def source (k : Kernel.Image) (e : Sample) (b : Bank) (x : Out) : Output Out :=
  match locate k x.pc with
  | some r => sourceAt k e b x r
  | none => ⟨.outside (.missing x.pc) x.frame.mem,b,[]⟩

def target (f : File) (k : Kernel.Image) (s : Saved) (e : Sample) (b : Bank) (p : Native) : Output Native :=
  match locate k p.1 with
  | some r => targetAt f k s e b p r
  | none => ⟨.outside (.missing p.1) p.2.f.mem,b,[]⟩

def Separate (f : File) (addr : Word) :=
  ∀ j : Nat, 0x100000 ≤ j → j < (text f).limit → PhysicalFetch.away addr 176 (UInt64.ofNat j)

/-- Dynamic preconditions mention source-side address ranges only; neither
successful execution nor the integrity of *post*-state control data is an
input. Stores not aimed at these protected bytes are unrestricted here. -/
def AllowedPort (f : File) (top : Nat) (x : Out) (o : Primitives.Op) :=
  (∀ a : Word, (x.frame.sp.toNat ≤ a.toNat ∧ a.toNat < top) ∨
    (0x100000 ≤ a.toNat ∧ a.toNat < (text f).limit) → PortEffects.Away (Ports.canonical x) a o) ∧
  (o = .control .idle → TimerWake.normal x.frame.sp) ∧
  (o = .enter → Separate f (Observable.regs x .di))

def Defined (f : File) (k : Kernel.Image) (top : Nat) (x : Out) :=
  match locate k x.pc with
  | some (.site s) => Allowed f top x.frame s.stmt
  | some (.port o) => AllowedPort f top x o
  | _ => True

structure Match (f : File) (k : Kernel.Image) (sz : Sizes) (top : Nat) (x : Out) (p : Native) : Prop where
  agree : Agrees p x
  here : ∃ r, At k sz top x r
  live : PrefixSites.Live k p
  text : PhysicalFetch.intact f x.frame.mem

def UserSafe (u : User) := u.cs = 35 ∧ u.ss = 27 ∧ u.ip < 0x800000000000 ∧ u.sp < 0x800000000000 ∧
    (u.flags &&& 0x202) = 0x202 ∧ (u.flags &&& ~~~(0x250fd7 : TrapReturn.W)) = 0

def Normal : End → Prop
  | .user u => UserSafe u
  | .missing _ => False
  | _ => True

inductive Related (f : File) (k : Kernel.Image) (sz : Sizes) (top : Nat) : Node Out → Node Native → Prop
  | inside {x p} : Match f k sz top x p → Related f k sz top (.inside x) (.inside p)
  | outside {a m} : Normal a → PhysicalFetch.intact f m → Related f k sz top (.outside a m) (.outside a m)

structure SameOutput (f : File) (k : Kernel.Image) (sz : Sizes) (top : Nat)
    (a : Output Out) (b : Output Native) : Prop where
  next : Related f k sz top a.next b.next
  state : a.bank = b.bank
  events : a.events = b.events

end FormLang.Machine.Supervisor
