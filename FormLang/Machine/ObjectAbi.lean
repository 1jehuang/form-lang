import FormLang.Machine.StackBytes

namespace FormLang.Machine.Obj
open Isa Proc StackBytes

/-- Context at the call boundary, before any saved-register pushes. -/
structure Call where
  caller : HW
  gp : Word

def Call.sp (c : Call) := c.caller.r 4
def Call.address (c : Call) := readLE c.caller.mem c.sp 8

def saved : List Nat := [3,5,12,13,14,15]

def keep : Nat → Nat
  | 0 => 15 | 1 => 14 | 2 => 13 | 3 => 12 | 4 => 5 | _ => 3

def inputs (m : Mode) (c : Call) : State :=
  ⟨fun i => if i < 6 then c.caller.r (arg i) else match m with
         | .regs h => c.caller.r (h i)
         | .spill => 0, c.caller.mem⟩

def prologue (c : Call) : Mode → List Uop
  | .regs _ => saved.map Uop.push ++ [.imm 15 c.gp]
  | .spill => [.zero 0] ++ List.replicate 21 (.push 0) ++
      [.push 9,.push 8,.push 1,.push 2,.push 6,.push 7,.offset 11 4 104,.imm 10 c.gp]

inductive Result where
  | void
  | one (a : Nat)
  | pair (a b : Nat)
  deriving Inhabited, Repr, DecidableEq

def Result.regs : Result → List Nat
  | .void => []
  | .one a => [a]
  | .pair a b => [a,b]

def legal (m : Mode) : Result → Bool
  | .void => true
  | .one a => m.has a && (match m with
    | .spill => true
    | .regs h => a < 6 || h a == 0)
  | .pair a b => a != b && a < 6 && b < 6 && m.has a && m.has b

def moves : Mode → Result → List Uop
  | _, .void => []
  | .regs h, .one a => if a < 6 then [.mov 0 (h a)] else []
  | .regs h, .pair a b => [.mov 0 (h a),.mov 2 (h b)]
  | .spill, .one a => [getSlot 0 a]
  | .spill, .pair a b => [getSlot 0 a,getSlot 2 b]

def epilogue (m : Mode) (o : Result) : List Uop :=
  moves m o ++ match m with
  | .regs _ => saved.reverse.map Uop.pop
  | .spill => [.offset 4 11 112]

def values (s : State) (t : HW) : Result → Prop
  | .void => True
  | .one i => t.r 0 = s.r i
  | .pair i j => t.r 0 = s.r i ∧ t.r 2 = s.r j

/-- Byte membership is computed modulo 2^64; stack and object data share a
single store. The return word is at cell n and excluded from scratch. -/
def Outside (c : Call) (n : Nat) (a : Word) : Prop :=
  ∀ i < n, ∀ j < 8, cell c.sp n i + UInt64.ofNat j ≠ a

def Data (c : Call) (n : Nat) (s : RAM) (t : RAM) : Prop :=
  ∀ a, Outside c n a → t a = s a

def Apart (c : Call) (n : Nat) (a : Word) (len : Nat) : Prop :=
  ∀ i ≤ n, ∀ j < 8, ∀ k < len, cell c.sp n i + UInt64.ofNat j ≠ a + UInt64.ofNat k

def safe (c : Call) (n : Nat) (s : State) : Instr → Prop
  | .basic (.ld _ a) | .basic (.st a _) => Apart c n (s.addr c.gp a true) 8
  | .basic (.ldw w _ a) | .basic (.stw w a _) => Apart c n (s.addr c.gp a false) w.bytes
  | _ => True

structure RegRel (c : Call) (h : Homes) (s : State) (t : HW) : Prop where
  sp : t.r 4 = c.sp - 48
  base : t.r 15 = c.gp
  homes : ∀ i, used h i → t.r (h i) = s.r i
  saves : ∀ i < 6, readLE t.mem (cell c.sp 6 i) 8 = c.caller.r (keep i)
  data : Data c 6 s.mem t.mem
  ret : readLE t.mem c.sp 8 = c.address

structure SpillRel (c : Call) (s : State) (t : HW) : Prop where
  sp : t.r 4 = c.sp - 216
  base : t.r 10 = c.gp
  index : t.r 11 = c.sp - 216 + 104
  slots : ∀ i < 27, readLE t.mem (cell c.sp 27 i) 8 = s.r i
  saves : ∀ i ∈ saved, t.r i = c.caller.r i
  data : Data c 27 s.mem t.mem
  ret : readLE t.mem c.sp 8 = c.address

def Rel (c : Call) (m : Mode) (s : State) (t : HW) : Prop :=
  match m with
  | .regs h => RegRel c h s t
  | .spill => SpillRel c s t

structure Returned (c : Call) (m : Mode) (o : Result) (s : State) (r : Word × HW) : Prop where
  target : r.1 = c.address
  sp : r.2.r 4 = c.sp + 8
  saves : ∀ i ∈ saved, r.2.r i = c.caller.r i
  values : values s r.2 o
  data : Data c m.words s.mem r.2.mem

variable {c : Call} {n : Nat} {s t : RAM} {a : Word} {k : Nat}

theorem Data.read (h : Data c n s t) (safe : Apart c n a k) :
    readLE t a k = readLE s a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [readLE,readLE,h a,ih]
    · intro i hi j hj l hl
      rw [UInt64.add_assoc, show (1 : Word) + UInt64.ofNat l = UInt64.ofNat (l+1) by
        rw [Nat.add_comm,UInt64.ofNat_add]; rfl]
      exact safe i hi j hj (l+1) (by omega)
    · intro i hi j hj
      simpa using safe i (by omega) j hj 0 (by omega)

theorem Data.write (h : Data c n s t) (a v : Word) (k : Nat) :
    Data c n (writeLE s a v k) (writeLE t a v k) := by
  induction k generalizing a v s t with
  | zero => exact h
  | succ k ih =>
    rw [writeLE, writeLE]
    apply ih
    intro p outside
    simp only [h p outside]

theorem Data.slot (h : Data c n s t) {i} (hi : i < n) (v : Word) :
    Data c n s (writeLE t (cell c.sp n i) v 8) := by
  intro p hp
  rw [write_away _ _ _ _ _ (hp i hi), h p hp]

theorem Apart.slot (h : Apart c n a k) (t : RAM) (v : Word) {i} (hi : i < n) :
    readLE (writeLE t a v k) (cell c.sp n i) 8 = readLE t (cell c.sp n i) 8 :=
  read_write_away _ _ _ _ _ _ fun l hl j hj => (h i (by omega) j hj l hl).symm

theorem Apart.ret (h : Apart c n a k) (t : RAM) (v : Word) :
    readLE (writeLE t a v k) c.sp 8 = readLE t c.sp 8 := by
  apply read_write_away
  intro l hl j hj
  simpa only [top] using (h n (Nat.le_refl n) j hj l hl).symm

end FormLang.Machine.Obj
