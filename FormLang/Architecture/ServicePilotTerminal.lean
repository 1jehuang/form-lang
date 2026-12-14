import FormLang.Architecture.ServicePilotReturn

/-! Pilot end_service through the caller return. Fixed opcode templates,
nonnegative immediate operands and forward branches. Model successful
identity reads, the observed comparisons and branch destinations, not fetch,
flags, diagnostic execution or interference. The supervisor chooses the
expected vector. No claim that a failed check clears memory. -/
namespace FormLang.Architecture.ServicePilotTerminal
open Backend.X64 Backend.X64.Scrub ServicePilotReset ServicePilotReturn
open Sys.KBootPages (le)

def bytes : ByteArray := ⟨#[
  0x48,0x8b,4,0x25,0,0x70,0x11,0,0x48,0x39,0x84,0x24,0x80,0,0,0,
  0x0f,0x85,0xf6,0,0,0,0x48,0x81,0xfb,0,0x90,0x10,0,0x0f,0x85,0xe9,
  0,0,0,0x48,0x3d,0x81,0,0,0,0x74,0x33,0x48,0x83,0x3c,0x25,0,
  0x70,0x10,0,1,0x0f,0x85,0xd2,0,0,0,0x48,0x83,0x3c,0x25,0xf8,0x8f,
  0x10,0,1,0x0f,0x85,0xc3,0,0,0,0x48,0x83,0xf8,0x20,0x75,0x0f,0x48,
  0x83,0x3c,0x25,0x28,0x90,0x10,0,0,0x0f,0x85,0xae,0,0,0]⟩

def check (b : ByteArray) := b.extract 0x151d 0x157b == bytes

def branch (b : ByteArray) (x : XSt) : Option Nat := do
  guard (check b)
  let c := b.extract 0x151d 0x157b
  let rax := x.m.mem (le c 4 4)
  let jne := fun n => 0x10051d+n+le c (n-4) 4
  if x.m.mem (x.r RSP+le c 12 4) ≠ rax then return jne 22
  if x.r 3 ≠ le c 25 4 then return jne 35
  if rax = le c 37 4 then return 0x100548 + le c 42 1
  if x.m.mem (le c 47 4) ≠ le c 51 1 then return jne 58
  if x.m.mem (le c 62 4) ≠ le c 66 1 then return jne 73
  if rax ≠ le c 76 1 then return 0x10056c + le c 78 1
  if x.m.mem (le c 83 4) ≠ le c 87 1 then return jne 94
  return 0x10057b

def allowed (x : XSt) : Prop :=
  let v := x.m.mem 0x117000
  x.m.mem (x.r RSP+128) = v ∧ x.r 3 = 0x109000 ∧
    (v = 129 ∨ (x.m.mem 0x107000 = 1 ∧ x.m.mem 0x108ff8 = 1 ∧
      (v ≠ 32 ∨ x.m.mem 0x109028 = 0)))

instance (x : XSt) : Decidable (allowed x) := by unfold allowed; infer_instance

theorem destination {b : ByteArray} (ok : check b) (x : XSt) :
    branch b x = some (if allowed x then 0x10057b else 0x100629) := by
  have site : b.extract 0x151d 0x157b = bytes := beq_iff_eq.mp ok
  unfold branch
  rw [ok,site]
  simp only [guard,ite_true,pure_bind,allowed]
  change (if x.m.mem (x.r RSP+128) ≠ x.m.mem 0x117000 then some 0x100629
    else if x.r 3 ≠ 0x109000 then some 0x100629
    else if x.m.mem 0x117000 = 129 then some 0x10057b
    else if x.m.mem 0x107000 ≠ 1 then some 0x100629
    else if x.m.mem 0x108ff8 ≠ 1 then some 0x100629
    else if x.m.mem 0x117000 ≠ 32 then some 0x10057b
    else if x.m.mem 0x109028 ≠ 0 then some 0x100629 else some 0x10057b) = _
  clear site ok; grind

/-- In particular, early retirement of a timer probe with a malformed
continuation and residual credit cannot proceed to an ordinary return. -/
theorem early_timer {b : ByteArray} (ok : check b) {x : XSt}
    (timer : x.m.mem 0x117000 = 32) (left : x.m.mem 0x109028 ≠ 0) :
    branch b x = some 0x100629 := by
  rw [destination ok,ite_eq_right (by simp [allowed,timer,left])]

theorem terminal {b : ByteArray} (ok : check b) (resetOK : ServicePilotReset.check b)
    (returnOK : ServicePilotReturn.check b) {x : XSt} (h : Ready x) (forward : x.df = false)
    (hits : ∀ k, k < 6 → Dispatch.Low.Hit x.m (suspended x+8*k) false) :
    (¬ allowed x ∧ branch b x = some 0x100629) ∨
    (allowed x ∧ branch b x = some 0x10057b ∧
      ∃ y z, XSteps reset 0 (enter x) 28 y 11283 ∧ fetchX reset 28 = some .ret ∧
        finish b y = some (x.m.mem (suspended x+48),z) ∧ Post x z) := by
  rw [destination ok]
  by_cases pass : allowed x
  · exact .inr ⟨pass,by rw [ite_eq_left pass],returns returnOK resetOK h forward hits⟩
  · exact .inl ⟨pass,by rw [ite_eq_right pass]⟩

end FormLang.Architecture.ServicePilotTerminal
