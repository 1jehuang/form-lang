import FormLang.Machine.Supervisor

namespace FormLang.Machine.Guard
open Proc GateOrigins Spine Supervisor

/-- Persistent descriptor bytes. RSP scratch and the idle counter are not in
    this region. Page-table contents may change at runtime. -/
def desc (a : Word) :=
  (0x122000 ≤ a.toNat ∧ a.toNat < 0x122040) ∨ (0x123000 ≤ a.toNat ∧ a.toNat < 0x123280)

def Keep (m n : RAM) : Prop := ∀ a, desc a → n a = m a

def mem : Node Out → RAM
  | .inside x => x.frame.mem
  | .outside _ m => m

def Protect (x : Out) : Route → Prop
  | .site d => ∀ a, desc a → Footprint.Away d.stmt x.frame a
  | .port o => (∀ a, desc a → PortEffects.Away (Ports.canonical x) a o) ∧
    (o = .enter → ∀ a, desc a → PhysicalFetch.away (Observable.regs x .di) 176 a)
  | _ => True

def Here (k : Kernel.Image) (x : Out) :=
  match locate k x.pc with
  | none => True
  | some r => Protect x r

theorem Keep.trans {m n p : RAM} (h : Keep m n) (g : Keep n p) : Keep m p :=
  fun a e => (g a e).trans (h a e)

theorem self (m : RAM) : Keep m m := fun _ _ => rfl

end FormLang.Machine.Guard
