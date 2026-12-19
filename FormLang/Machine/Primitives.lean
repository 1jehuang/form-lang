import FormLang.Machine.Resolve
import FormLang.Machine.RawControl
import FormLang.Machine.RawConsole
import FormLang.Machine.RawEntropy
import FormLang.Machine.RepCall

namespace FormLang.Machine.Primitives
open Proc

inductive Op where
  | enter
  | memory (h : RawMemory.Helper)
  | putByte | burst | debug | halt
  | control (b : RawControl.Block)
  | entropy | wall
  deriving DecidableEq

def Op.arity : Op → Nat
  | .memory h => (RepCall.symbol h).2
  | .debug => 3
  | .entropy => 2
  | .control b => match b with
    | .setGS | .setFS | .invalidate | .switchRoot | .save | .load => 1
    | _ => 0
  | _ => 1

def Op.pc (o : Op) (r : Raw) : Nat := match o with
  | .enter => 0x1004d1
  | .memory h => RawMemory.entry r.compact h
  | .putByte => r.emit
  | .burst => r.emit + 17
  | .debug => r.emit + 22
  | .halt => r.halt
  | .control b => RawControl.pc r.idle r.flush b
  | .entropy => r.entropy
  | .wall => r.base - 7

/-- Public entries in link order. Shared tails writeBase and join are not ports. -/
def ops (r : Raw) : List Op :=
  [.enter, .memory .kCopy] ++
  (if r.compact then [] else [.memory .kZero]) ++
  [.memory .kFill, .putByte, .burst, .debug, .halt, .control .idle,
   .control .setGS, .control .getGS, .control .setFS, .control .getFS,
   .control .clock, .control .fault, .control .root, .control .invalidate,
   .memory .kPrefix] ++
  (if r.compact then [] else [.memory .kVacant]) ++ [.memory .kSetWords] ++
  (if r.compact then [] else [.control .flush]) ++
  [.control .switchRoot, .control .save, .control .load, .entropy, .wall]

def Op.present (o : Op) (r : Raw) : Prop := o ∈ ops r

theorem ports_eq (r : Raw) : r.ports = (ops r).map (fun o => (o.pc r, o.arity)) := by
  obtain ⟨c⟩ := r
  cases c <;> rfl

theorem mem_ports_iff (r : Raw) (p n : Nat) :
    (p,n) ∈ r.ports ↔ ∃ o : Op, o.present r ∧ o.pc r = p ∧ o.arity = n := by
  rw [ports_eq, List.mem_map]
  simp only [Prod.mk.injEq, Op.present]

theorem Op.arity_le (o : Op) : o.arity ≤ 6 := by
  cases o with
  | memory h => cases h <;> decide
  | control b => cases b <;> decide
  | _ => decide

theorem Op.pc_lt_base {r : Raw} {o : Op} (h : o.present r) : o.pc r < r.base := by
  suffices ∀ a ∈ ops r, a.pc r < r.base from this o h
  obtain ⟨c⟩ := r
  cases c <;> decide

theorem Op.unique {r : Raw} {a b : Op} (ha : a.present r) (hb : b.present r)
    (e : a.pc r = b.pc r) : a = b := by
  suffices ∀ x ∈ ops r, ∀ y ∈ ops r, x.pc r = y.pc r → x = y from this a ha b hb e
  obtain ⟨c⟩ := r
  cases c <;> decide

end FormLang.Machine.Primitives
