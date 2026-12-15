import FormLang.Architecture.ServicePlatformInitCode

/-! Local CMP/Jcc projections only. Hardware interpretation assumes a representable
RAX, flat addresses and uninterrupted execution of the selected pair. -/
namespace FormLang.Architecture.ServicePlatformInitGuard
open Backend.X64ShippedAccept ServicePlatformInitCode ServicePlatformSnapshot

/-- Decode the unsigned immediate and forward target. Reject negative
sign-extended operands rather than interpreting them as natural numbers. -/
private def decode (b : ByteArray) (fuel : Bool) (next : Nat) : Option (Nat × Nat) := do
  let n := if fuel then 6 else 4
  guard (b.size == n + 6 && b[0]? == some 0x48)
  if fuel then
    guard (b[1]? == some 0x3d)
  else
    guard (b[1]? == some 0x83 && b[2]? == some 0xf8)
  guard (b[n]? == some 0x0f && b[n+1]? == some (if fuel then 0x87 else 0x85))
  let imm := if fuel then Sys.KBootPages.le b 2 4 else Sys.KBootPages.le b 3 1
  let rel := Sys.KBootPages.le b (n + 2) 4
  guard (imm < (if fuel then 2^31 else 128))
  guard (rel < 2^31)
  return (imm, next + rel)

def gasPC (b : ByteArray) (i : Bool) (rax : Nat) : Option Nat :=
  let next := reservePC i - 31
  (decode (b.extract (next - 0xff00c) (next - 0xff000)) true next).map fun p =>
    if rax ≤ p.1 then next else p.2

private def decision (b : ByteArray) (pc rax : Nat) : Option Nat :=
  (decode (b.extract (pc - 0xff000) (pc + 10 - 0xff000)) false (pc + 10)).map fun p =>
    if rax = p.1 then pc + 10 else p.2

def reserveNext (b : ByteArray) (i : Bool) := decision b (reservePC i)
def dispatchNext (b : ByteArray) (i : Bool) := decision b (dispatchPC i)

structure Guards (b : ByteArray) : Prop where
  fuel : ∀ i v, gasPC b i v = some (if v ≤ 256 then reservePC i - 31 else 0x101050)
  reserve : ∀ i v, reserveNext b i v = some (if v = 1 then reservePC i + 10 else 0x101050)
  dispatch : ∀ i v, dispatchNext b i v = some (if v = 1 then dispatchPC i + 10 else 0x101050)

private theorem project {p : Option (Nat × Nat)} {imm target : Nat}
    {f : Nat × Nat → Nat} (h : p = some (imm, target)) :
    p.map f = some (f (imm, target)) := by rw [h]; rfl

theorem guards {initial ram} (h : ServicePlatform.Handoff initial ram) (pad : BootByteWalk.Bytes) :
    Guards (ServicePlatformSnapshot.image ram pad) := by
  constructor
  all_goals
    intro i v
    cases i <;> simp only [gasPC, reserveNext, dispatchNext, decision]
  all_goals
    rw [window h pad _ _ (by decide) (by decide), stagedView.extract]
    first | apply project (imm := 256) (target := 0x101050) | apply project (imm := 1) (target := 0x101050)
    decide +kernel

#print axioms guards
end FormLang.Architecture.ServicePlatformInitGuard
