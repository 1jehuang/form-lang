import FormLang.Architecture.ServicePlatformDoneDecode
import FormLang.Architecture.ServicePlatformDoneImage

/-! Projected DONE and putc instruction steps. Fetch and LODSB use the
current word image. CALL uses the projected stack just as in the row model.
The immediate OUT records EAX, not a UART byte. HLT is the fallthrough
if that OUT does not terminate the environment. No physical halt claim. -/
namespace FormLang.Architecture.ServicePlatformDoneStep
open Backend.X64 BootSerialReturn
open ServicePlatformInitBytes (byte)
open ServicePlatformDoneDecode (fetch)

def act (s : S) (n : Nat) (op : ServicePlatformDoneDecode.Op) : S :=
  let nx := s.pc + n
  let x := s.x
  match op with
  | .esi v => {s with pc := nx, x := x.set 6 v}
  | .ebx v => {s with pc := nx, x := x.set 3 v}
  | .go d => {s with pc := jump nx d}
  | .lods =>
    let a := x.r 6
    let v := (byte x a).toNat
    let p := if x.df then (a + 2^64 - 1) % 2^64 else (a + 1) % 2^64
    {s with pc := nx, x := (setAl x v).set 6 p}
  | .test => {s with pc := nx, x := {x with cf := false, zf := decide (al x = 0)}}
  | .jz d => {s with pc := if x.zf then jump nx d else nx}
  | .call d => {s with pc := jump nx d, x := BootCallSite.call x nx}
  | .copy => {s with pc := nx, x := x.set 0 (x.r 3 % 2^32)}
  | .out p => {s with pc := nx, log := s.log ++ [.wr p (x.r 0 % 2^32)]}
  | .halt => {s with pc := nx}

def step (lsr : Nat → Nat) (s : S) : Option S := do
  if 0x101031 ≤ s.pc ∧ s.pc < 0x101044 then
    let ds := nats (ServiceLoader.block (byte s.x) 0x101031 19)
    let (op,k) ← decodeOp (ds.drop (s.pc - 0x101031))
    return BootSerialReturn.exec lsr op k s
  guard (0x101044 ≤ s.pc ∧ s.pc < 0x10106b)
  let (op,k) ← fetch (byte s.x) s.pc
  return act s k op

inductive Path (lsr : Nat → Nat) : S → S → Nat → Prop where
  | refl (s : S) : Path lsr s s 0
  | step {s t u n} : step lsr s = some t → Path lsr t u n → Path lsr s u (n+1)

def run (lsr : Nat → Nat) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (step lsr s).bind (run lsr n)

variable {lsr : Nat → Nat} {s t u : S} {n k pc : Nat}

theorem Path.one (h : ServicePlatformDoneStep.step lsr s = some t) : Path lsr s t 1 := .step h (.refl t)

theorem Path.append (a : Path lsr s t n) (b : Path lsr t u k) : Path lsr s u (n+k) := by
  induction a with
  | refl => simpa using b
  | step h _ ih => rw [Nat.add_right_comm]; exact .step h (ih b)

theorem Path.exec (p : Path lsr s t n) : run lsr n s = some t := by
  induction p with
  | refl => rfl
  | step h _ ih => rw [run,h]; exact ih

theorem site {op} (lsr : Nat → Nat) (atPC : s.pc = pc)
    (range : 0x101044 ≤ pc ∧ pc < 0x10106b)
    (code : fetch (byte s.x) pc = some (op,k)) : step lsr s = some (act s k op) := by
  simp only [step,atPC,ite_eq_right (show ¬(0x101031 ≤ pc ∧ pc < 0x101044) by omega),
    range,guard,code]
  rfl

theorem port {op} (lsr : Nat → Nat) (img : ServicePlatformFinalText.Linked (byte s.x))
    (range : 0x101031 ≤ s.pc ∧ s.pc < 0x101044)
    (code : fixed s.pc = some (op,k)) : step lsr s = some (BootSerialReturn.exec lsr op k s) := by
  have a : ¬(0x1003cc ≤ s.pc ∧ s.pc < 0x1003ee) := by omega
  have b : ¬(0x101010 ≤ s.pc ∧ s.pc < 0x101031) := by omega
  simp only [fixed,window,ite_eq_right a,ite_eq_right b,ite_eq_left range] at code
  simp only [step,ite_eq_left range,img.putc,code]
  rfl

#print axioms Path.one
#print axioms Path.append
#print axioms Path.exec
#print axioms site
#print axioms port
end FormLang.Architecture.ServicePlatformDoneStep
