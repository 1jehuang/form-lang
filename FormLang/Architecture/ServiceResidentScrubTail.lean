import FormLang.Architecture.ServiceResidentScrubCore

namespace FormLang.Architecture.ServiceResidentWipe.Scrub

def result (b : ByteArray) (r : Regs) (ws ps : List Nat) : S :=
  ⟨0x11e0b0, finish b r (r 3), true, false, false, ws, ps, some (0xf4, r 3 % 2^32)⟩

-- The two MOVs preserve the incoming ZF until the first self-XOR.
private theorem tailFrom {b} (h : check b) (rd : Reader) (r : Regs) (ws ps : List Nat) (z : Bool) :
    Path rd {core 0x11e083 r ws ps with zf := z} (result b r ws ps) 17 := by
  have regs : put (put r 0 (r 3 % 2^32)) 4 0x11b020 =
      (fun q => if q = 0 then r 3 % 2^32 else if q = 4 then 0x11b020 else r q) := by
    funext q
    by_cases e : q = 0 <;> simp [put,e]
  let r0 := put r 0 (r 3 % 2^32)
  let r4 := put r0 4 0x11b020
  refine Path.step (u := {core 0x11e085 r0 ws ps with zf := z}) (fun t => at_11e083 t) rfl ?_
  refine Path.step (u := {core 0x11e08a r4 ws ps with zf := z}) (fun t => at_11e085 t) rfl ?_
  let r1 := put r4 1 0
  refine Path.step (u := core 0x11e08c r1 ws ps) (fun t => at_11e08a t) rfl ?_
  let r2 := put r1 2 0
  refine Path.step (u := core 0x11e08e r2 ws ps) (fun t => at_11e08c t) rfl ?_
  let r3 := put r2 3 0
  refine Path.step (u := core 0x11e090 r3 ws ps) (fun t => at_11e08e t) rfl ?_
  let r5 := put r3 5 0
  refine Path.step (u := core 0x11e092 r5 ws ps) (fun t => at_11e090 t) rfl ?_
  let r6 := put r5 6 0
  refine Path.step (u := core 0x11e094 r6 ws ps) (fun t => at_11e092 t) rfl ?_
  let r7 := put r6 7 0
  refine Path.step (u := core 0x11e096 r7 ws ps) (fun t => at_11e094 t) rfl ?_
  let r8 := put r7 8 0
  refine Path.step (u := core 0x11e099 r8 ws ps) (fun t => at_11e096 t) rfl ?_
  let r9 := put r8 9 0
  refine Path.step (u := core 0x11e09c r9 ws ps) (fun t => at_11e099 t) rfl ?_
  let r10 := put r9 10 0
  refine Path.step (u := core 0x11e09f r10 ws ps) (fun t => at_11e09c t) rfl ?_
  let r11 := put r10 11 0
  refine Path.step (u := core 0x11e0a2 r11 ws ps) (fun t => at_11e09f t) rfl ?_
  let r12 := put r11 12 0
  refine Path.step (u := core 0x11e0a5 r12 ws ps) (fun t => at_11e0a2 t) rfl ?_
  let r13 := put r12 13 0
  refine Path.step (u := core 0x11e0a8 r13 ws ps) (fun t => at_11e0a5 t) rfl ?_
  let r14 := put r13 14 0
  refine Path.step (u := core 0x11e0ab r14 ws ps) (fun t => at_11e0a8 t) rfl ?_
  let r15 := put r14 15 0
  refine Path.step (u := core 0x11e0ae r15 ws ps) (fun t => at_11e0ab t) rfl ?_
  have done : finish b r (r 3) = r15 := by
    unfold finish
    rw [decoded h]
    simp only [resident, ← regs]
    rfl
  refine Path.step (fun t => at_11e0ae t) ?_ (.refl _)
  unfold result
  rw [done]
  change some {core 0x11e0b0 r15 ws ps with out := some (0xf4, r 3 % 2^32 % 2^32)} = _
  rw [Nat.mod_mod]
  rfl

theorem tail {b} (h : check b) (rd : Reader) (r : Regs) (ws ps : List Nat) :
    Path rd (core 0x11e083 r ws ps) (result b r ws ps) 17 :=
  tailFrom h rd r ws ps true

theorem mismatch {b} (h : check b) (rd : Reader) (r : Regs) (ws ps : List Nat) :
    Path rd {core 0x11e07e r ws ps with zf := false} (result b (put r 3 0x12) ws ps) 18 :=
  .step (fun t => at_11e07e t) rfl (tailFrom h rd (put r 3 0x12) ws ps false)

#print axioms tail
#print axioms mismatch
end FormLang.Architecture.ServiceResidentWipe.Scrub
