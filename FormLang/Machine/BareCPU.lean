import FormLang.Machine.EndToEnd
import FormLang.Machine.NativeLayout
import FormLang.Machine.EntryIntegrity

/-!
# A source-independent stepper for the bootable ELF

No symbol file, Form program, list of cutpoints, instruction counts or
precomputed branch edges are inputs. Every ordinary step decodes one
instruction from current RAM. The fixed entry/privilege layer uses the
specified block semantics, only after comparing the installed prefix to
the exact template region in the admitted file. Each such boundary (and
each external interaction) is one model step, **not** a cycle claim.
-/
namespace FormLang.Machine.BareCPU
open Proc Supervisor Session EndToEnd NativeLayout

abbrev Registers := State Native

/-- Decode misses are *not* divide errors. A genuine #DE records the RIP
of the faulting instruction and leaves the current memory visible. -/
def ordinary (f : File) (p : Nat) (t : CPU) (b : Ports.Bank) : Option (Output Native) :=
  match PhysicalFetch.step f p t with
  | some y => some ⟨.inside y,b,[]⟩
  | none => match (PhysicalFetch.view f t.f.mem).fetch p with
    | some (.plain .div,_) => some ⟨.outside (.divide p) t.f.mem,b,[]⟩
    | _ => none

/-- The fixed service layer has external input (e.g., actual entropy
samples). The address of the HLT continuation comes from the layout. -/
def effect (r : Raw) (s : TrapReturn.Saved) (e : Sample) (t : CPU)
    (a : Ports.Effect) : Output Native :=
  match a.action with
  | .ret v => ⟨.inside (ret e {t.f with mem := a.mem} v),a.bank,a.events⟩
  | .stop => ⟨.outside .halt a.mem,a.bank,a.events⟩
  | .enter addr => restore a.bank {s with tag := 0} a.mem addr
  | .idle =>
    match TimerWake.run r.idle e.wake a.mem t.f.sp e.snapshot e.flags with
    | none => ⟨.outside .waitIRQ a.mem,a.bank,[]⟩
    | some (m,_,_,_,toPC,sp) =>
      ⟨.inside (toPC.toNat,{t with f := {t.f with mem := m, sp := sp},cf := false,zf := true}),
        a.bank,[.tick]⟩

def call (f : File) (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank)
    (p : Nat) (t : CPU) : Option (Output Native) := do
  let r := raw f
  if r.base ≤ p then ordinary f p t b else
    if EntryIntegrity.pristine f t.f.mem r.base then
      if p = 0x10020b then some (fatal t.f.mem b)
      else if p = 0x1004bd then
        if PackedTrap.view t.f.mem t.f.sp 144 = 35 then some (restore b s t.f.mem t.f.sp)
        else some (fatal t.f.mem b)
      else
        let o ← helper r p
        return effect r s e t (Ports.eval b e.device t o)
    else none

def step (f : File) (e : Input) (t : Registers) : Option Registers :=
  match t.out.next with
  | .inside p => (call f t.saved e.sample t.out.bank p.1 p.2).map fun out => {t with out}
  | .outside (.user u) m =>
    match e.user u m t.out.bank with
    | some r => if EntryIntegrity.pristine f (pending r m) (raw f).base then
        deliver f r m t.out.bank else none
    | none => some (quiet t)
  | .outside _ _ => some (quiet t)

/-- Absolute time, so ordinary instructions neither consume future input
prematurely nor require a separately guessed trace of device results. -/
def run (f : File) (env : Nat → Input) : Nat → Nat → Registers → Option Registers
  | _, 0, t => some t
  | j, n+1, t => (step f (env j) t).bind (run f env (j+1) n)

def boot (f : File) (w : World) := ColdStart.target f w.ram w.arg w.cpu w.bank w.cr0

def execute (f : File) (w : World) (ticks : Nat) := (boot f w).bind (run f w.input 0 ticks)

theorem add (f : File) (env : Nat → Input) (j n m : Nat) (t : Registers) :
    run f env j (n+m) t = (run f env j n t).bind (run f env (j+n) m) := by
  induction n generalizing j t with
  | zero => simp [run]
  | succ n ih =>
    cases h : step f (env j) t <;> simp [Nat.succ_add,run,h,ih,Nat.add_assoc]

theorem extend {f : File} {w : World} {j : Nat} {t : Registers}
    (done : execute f w j = some t) (m : Nat) :
    execute f w (j+m) = run f w.input j m t := by
  unfold execute at done ⊢
  obtain ⟨u,a,b⟩ := Option.bind_eq_some_iff.mp done
  rw [a,Option.bind_some,add,b,Option.bind_some,Nat.zero_add]

end FormLang.Machine.BareCPU
