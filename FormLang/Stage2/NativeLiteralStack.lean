import FormLang.Stage2.NativeLiteralDivide

/-! The literal program and representation of its three pending digits. -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 NativeRuntime
local infixr:30 " >>> " => Stmt.seq

def digit := Stmt.ifz 3 .skip (imm 8 4095 >>> sub 6 8 6)
def large := imm 8 (2^31-1) >>> sub 17 5 8
def save :=
  digit >>> copy 20 19 >>> copy 19 18 >>> copy 18 6 >>>
  imm 9 1 >>> add 18 18 9 >>>
  Stmt.ifz 3 (copy 5 13) (sub 5 13 9) >>> large

def lowAdd (op : Nat) :=
  Stmt.ifz 6 .skip (emitChunkStmt (op, [(4,7,5), (4,15,5), (6,20,0)]))
def upper :=
  emitChunkStmt (0x37, [(4,7,5), (13,12,0)]) >>> lowAdd 0x1b
def baseCase :=
  imm 8 2048 >>> sub 8 8 5 >>> Stmt.ifz 8
    (divide >>> digit >>> Stmt.ifz 3 .skip (imm 8 (2^20) >>> sub 13 8 13) >>> upper)
    (copy 6 5 >>> digit >>> emitChunkStmt (0x13, [(4,7,5), (6,20,0)]))
def roll := copy 18 19 >>> copy 19 20 >>> imm 20 0
def pop :=
  emitChunkStmt (0xc01013, [(4,7,5), (4,15,5)]) >>>
  sub 6 18 9 >>> lowAdd 0x13 >>> roll
def body := Stmt.whilenz 17 (divide >>> save) >>> baseCase >>> Stmt.whilenz 18 pop

def start (tail : Stmt) :=
  imm 8 (2^63-1) >>> sub 3 5 8 >>>
  Stmt.ifz 3 .skip (imm 8 (2^64-1) >>> sub 5 8 5) >>>
  imm 18 0 >>> imm 19 0 >>> imm 20 0 >>> large >>> tail

section
deriving instance DecidableEq for Basic, Instr, Stmt

/-- This closed syntactic equality is checked once by the kernel rather than
unfolding the Sys block machinery during execution proofs. -/
theorem code : Sys.gen emit = start body := by decide +kernel

attribute [-instance] instDecidableEqBasic instDecidableEqInstr instDecidableEqStmt
end

/-- Only writes to the output span are allowed. -/
structure Wrote (s : MSt) (ws : List Nat) (t : MSt) : Prop where
  mem : t.mem = writeWords s.mem (s.regs 2) ws
  ptr : t.regs 2 = s.regs 2 + ws.length

theorem Wrote.trans {s t u : MSt} {xs ys : List Nat} (a : Wrote s xs t) (b : Wrote t ys u) :
    Wrote s (xs ++ ys) u := by
  constructor
  · rw [b.mem, a.mem, a.ptr, writeWords_append]
  · rw [b.ptr, a.ptr, List.length_append,Nat.add_assoc]

def slot : List Nat → Nat
  | [] => 0
  | x::_ => x+1

structure Stack (d : Nat) (xs : List Nat) (s : MSt) : Prop where
  rd : 5 + s.regs 4 = d
  a : s.regs 18 = slot xs
  b : s.regs 19 = slot xs.tail
  c : s.regs 20 = slot xs.tail.tail
  len : xs.length ≤ 3

structure Ready (d : Nat) (neg : Bool) (x : Nat) (xs : List Nat) (s : MSt) : Prop
    extends Stack d xs s where
  sign : decide (s.regs 3 ≠ 0) = neg
  input : s.regs 5 = x
  test : s.regs 17 = x - (2^31-1)

private theorem save_run {d neg x xs s t} (start : Ready d neg x xs s)
    (room : xs.length < 3) (div : Result s t) :
    let u := lrun save t
    Wrote s [] u ∧ Ready d neg (next neg x) (low neg x :: xs) u := by
  rcases start with ⟨⟨rd,a,b,c,len⟩,sign,input,test⟩
  rcases div with ⟨⟨m,p,g,r,z,j,k,l⟩,hi,lo⟩
  cases neg <;> simp at sign
  all_goals
    refine ⟨⟨?_,?_⟩,⟨⟨?_,?_,?_,?_,by simp; omega⟩,?_,?_,?_⟩⟩ <;>
      simp [save,digit,copy,large,imm,sub,add,slot,lrun,execB,g,sign,input,rd,a,b,m,p,r,j,k,hi,lo,
        next,low,writeWords]

theorem push_run {d neg x xs s} (start : Ready d neg x xs s)
    (room : xs.length < 3) (hx : x < 2^63) :
    Runs (divide >>> save) s fun u => Wrote s [] u ∧ Ready d neg (next neg x) (low neg x :: xs) u := by
  apply Runs.seq
  apply (divide_run s (start.input ▸ hx : s.regs 5 < 2^63)).mono
  intro t div
  exact Runs.lf (by decide) (save_run start room div)

end FormLang.Stage2.NativeLiteral.Runtime
