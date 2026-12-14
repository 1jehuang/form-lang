import FormLang.Architecture.ServicePilotConsole

/-! After the initial reset returns, check the two probe calls and the
conditions for starting serial work and reporting success. The layout gate
resolves the two variable C call displacements. Assume successful sequential
operations, intact returns and the observed EAX and counter values. This
projection does not prove progress of either probe or correctness of C. -/
namespace FormLang.Architecture.ServicePilotStart
open Sys.KBootPages (le)

def probes : ByteArray := ⟨#[
  0x48,0xc7,4,0x25,0,0x70,0x11,0,6,0,0,0,0xe8,0x4d,0,0,0,
  0x48,0xc7,4,0x25,0,0x70,0x11,0,32,0,0,0,0xe8,0x3c,0,0,0,
  0x48,0xc7,4,0x25,0,0x70,0x11,0,129,0,0,0,0xe8]⟩

def gate : ByteArray := ⟨#[0x83,0xf8,1,0x0f,0x85,0x46,2,0,0,
  0x48,0x83,0x3c,0x25,0x18,0x70,0x11,0,4,0x0f,0x85,0x37,2,0,0,0xe8]⟩

def finish : ByteArray := ⟨#[0x83,0xf8,1,0x0f,0x85,0x29,2,0,0,0xe9,0xf4,1,0,0,
  0x31,0xff,0x31,0xf6,0x31,0xd2,0x31,0xc9,0xeb,0]⟩

def marker : List UInt8 := [0x48,0xc7,4,0x25,0,0x10,0x20,0,1,0,0,0,0x6a,1]

def check (b : ByteArray) :=
  b.extract 0x13a7 0x13d6 == probes && b.extract 0x13da 0x13f3 == gate &&
  b.extract 0x13f7 0x140f == finish &&
  b.extract 0x15f9 0x1601 == (⟨#[0x48,0x8b,0x3c,0x25,0x18,0x70,0x11,0]⟩ : ByteArray) &&
  b.extract 0x19009 0x19029 == (⟨(marker ++ [15,11] ++ marker ++ [0xeb,0xfe]).toArray⟩ : ByteArray)

theorem linked {b : ByteArray} (ok : check b) :
    let p := b.extract 0x13a7 0x13d6
    let g := b.extract 0x13da 0x13f3
    let f := b.extract 0x13f7 0x140f
    [4,21,38].map (fun i => le p i 4) = [0x117000,0x117000,0x117000] ∧
    [8,25,42].map (fun i => le p i 4) = [6,32,129] ∧
    0x1003b8 + le p 13 4 = 0x100405 ∧ 0x1003c9 + le p 30 4 = 0x100405 ∧
    0x10040f + le f 23 1 = 0x10040f ∧ le g 13 4 = 0x117018 ∧
    le (b.extract 0x15f9 0x1601) 4 4 = le g 13 4 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2]
  decide +kernel

/-- First component: did we reach the serial CALL? Second: terminal PC. -/
def route (b : ByteArray) (boot calls serial : Nat) : Bool × Nat :=
  let g := b.extract 0x13da 0x13f3
  let f := b.extract 0x13f7 0x140f
  if boot ≠ le g 2 1 then (false,0x1003e3 + le g 5 4)
  else if calls ≠ le g 17 1 then (false,0x1003f2 + le g 20 4)
  else if serial ≠ le f 2 1 then (true,0x100400 + le f 5 4)
  else (true,0x100405 + le f 10 4)

theorem routing {b : ByteArray} (ok : check b) (boot calls serial : Nat) :
    route b boot calls serial =
      (decide (boot = 1 ∧ calls = 4),
       if boot = 1 ∧ calls = 4 ∧ serial = 1 then 0x1005f9 else 0x100629) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  unfold route
  rw [ok.1.1.1.2,ok.1.1.2]
  change (if boot ≠ 1 then (false,0x100629) else if calls ≠ 4 then (false,0x100629)
    else if serial ≠ 1 then (true,0x100629) else (true,0x1005f9)) = _
  clear ok; grind

theorem success {b : ByteArray} (ok : check b) (console : ServicePilotConsole.check b)
    (wipe : ServicePilotWipe.check b) (boot calls serial : Nat) (first last : Bool)
    (ready : Nat → Bool) :
    (ServicePilotConsole.result b (decide ((route b boot calls serial).2 = 0x1005f9))
      first last ready).2 = 16 ↔
    (boot = 1 ∧ calls = 4 ∧ serial = 1) ∧ last ∧
      (ServicePilotConsole.send ready (ServicePilotConsole.limit b) 0
        (ServicePilotConsole.count b true)).2 := by
  rw [ServicePilotConsole.success_iff console wipe,routing ok]
  by_cases h : boot = 1 ∧ calls = 4 ∧ serial = 1
  · simp [h]
  · simp [h]

end FormLang.Architecture.ServicePilotStart
