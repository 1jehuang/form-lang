import FormLang.Architecture.ServicePlatformNormalizeTrace

namespace FormLang.Architecture.ServicePlatformNormalizeFrame
open Sys.X86Trap (St deliver)
open BootByteWalk ServicePlatformNormalize

private theorem atPC {pc : Nat} {xs : List UInt8} {s : State} {j op n}
    (a : s.cpu.rip = pc+j) (b : ServicePlatformNormalizeDecode.decode (xs.drop j) = some (op,n)) :
    step pc xs s = some (act op n s) := by
  simp [step,a,b,guard]

private theorem stopped (exit : Bool) (s : State) (pc : s.cpu.rip = 0x100239) :
    step (entry exit) (code exit) s = none := by
  unfold step
  rw [pc]
  cases exit <;> rfl

/-- The two PUSH slots may coincide at zero. Add the width after subtracting
    the first slot's offset so the exclusion holds even in that case. -/
theorem frame (exit : Bool) (gf : Nat → Nat) (u : St) (m : Bytes)
    {j : Nat} {z : State}
    (ok : run (entry exit) (code exit) j ⟨deliver (entry exit) gf u,m⟩ = some z) :
    j ≤ ServicePlatformNormalize.cost exit ∧
    (z.cpu.rip = 0x100239 ↔ j = ServicePlatformNormalize.cost exit) ∧
    z.cpu.gpr = u.gpr ∧ z.cpu.rflags = gf u.rflags ∧
    ∀ a, (a < 8*u.rsp0-56 ∨ 8*u.rsp0-48+8 ≤ a) → z.ram a = m a := by
  let s := State.mk (deliver (entry exit) gf u) m
  let p := act (.push 0) 2 s
  let q := act (.push (if exit then 129 else 128)) 5 p
  have one : step (entry exit) (code exit) s = some p :=
    atPC (j := 0) rfl (by cases exit <;> rfl)
  have two : step (entry exit) (code exit) p = some q :=
    atPC (j := 2) rfl (by cases exit <;> rfl)
  have off₁ : ∀ a, (a < 8*u.rsp0-56 ∨ 8*u.rsp0-48+8 ≤ a) → p.ram a = m a := by
    intro a h
    apply ServicePlatformNormalizePush.off 0 2 s.cpu m a
    change a < 8*(u.rsp0-5-1) ∨ 8*(u.rsp0-5-1)+8 ≤ a
    omega
  have off₂ : ∀ a, (a < 8*u.rsp0-56 ∨ 8*u.rsp0-48+8 ≤ a) → q.ram a = m a := by
    intro a h
    refine Eq.trans (ServicePlatformNormalizePush.off (if exit then 129 else 128) 5 p.cpu p.ram a ?_) (off₁ a h)
    change a < 8*(u.rsp0-5-1-1) ∨ 8*(u.rsp0-5-1-1)+8 ≤ a
    omega
  change run _ _ j s = some z at ok
  cases j with
  | zero =>
    rw [run, Option.some.injEq] at ok
    subst z
    refine ⟨Nat.zero_le _, ?_, rfl, rfl, fun _ _ => rfl⟩
    change entry exit = _ ↔ _
    cases exit <;> decide
  | succ j =>
    rw [run, one, Option.bind_some] at ok
    cases j with
    | zero =>
      rw [run, Option.some.injEq] at ok
      subst z
      refine ⟨by cases exit <;> decide, ?_, rfl, rfl, off₁⟩
      change entry exit + 2 = _ ↔ _
      cases exit <;> decide
    | succ j =>
      rw [run, two, Option.bind_some] at ok
      cases j with
      | zero =>
        rw [run, Option.some.injEq] at ok
        subst z
        refine ⟨by cases exit <;> decide, ?_, rfl, rfl, off₂⟩
        change entry exit + 7 = _ ↔ _
        cases exit <;> decide
      | succ j =>
        rw [run] at ok
        cases exit
        · have jump : step (entry false) (code false) q = some (act (.jump 7) 2 q) := atPC (j := 7) rfl rfl
          rw [jump, Option.bind_some] at ok
          cases j with
          | zero =>
            rw [run, Option.some.injEq] at ok
            subst z
            exact ⟨by decide, ⟨fun _ => rfl, fun _ => rfl⟩, rfl, rfl, off₂⟩
          | succ j =>
            have stop : step (entry false) (code false) (act (.jump 7) 2 q) = none := stopped _ _ rfl
            rw [run, stop, Option.bind_none] at ok
            cases ok
        · have stop : step (entry true) (code true) q = none := stopped _ _ rfl
          rw [stop, Option.bind_none] at ok
          cases ok

#print axioms frame
end FormLang.Architecture.ServicePlatformNormalizeFrame
