import FormLang.Architecture.ServiceResidentFabricPhase
import FormLang.Architecture.ServiceResidentFabricStatic
import FormLang.Architecture.ServiceResidentFabricAccess

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Commutation in the fixed 64-bit resident projection. -/
theorem action {s : S} {op : Op} (h : Permit s op) (st d : Status) (k : Nat) (m : Bytes) :
    act st d op k (overlay m s) = overlay m (act st d op k s) := by
  let put := fun v => {s with pc := s.pc+k, base := v}
  let t := overlay m {s with pc := s.pc+k}
  cases op
  case je | jne | jae | input => simp only [act, apply_ite (overlay m)]; rfl
  case storeDi => exact congrArg put (store (p := prev s.di) (.inl h) m s.base s.ax.toUInt8)
  case store8 => exact congrArg put (store (p := prev s.r8) (.inr h) m s.base s.ax.toUInt8)
  case store11 => exact congrArg put (store (p := prev s.r11) (.inr h) m s.base s.ax.toUInt8)
  case saveBP => exact congrArg put (save_at (s := s) h (off := 0x60) (by decide) (by decide) m (s.bp))
  case save13 => exact congrArg put (save_at (s := s) h (off := 0x70) (by decide) (by decide) m (s.base.r 13))
  case save14 => exact congrArg put (save_at (s := s) h (off := 0x78) (by decide) (by decide) m (s.base.r 14))
  case save3 => exact congrArg put (save_at (s := s) h (off := 0x58) (by decide) (by decide) m (s.bx))
  case save12 => exact congrArg put (save_at (s := s) h (off := 0x68) (by decide) (by decide) m (s.r12))
  case save15 => exact congrArg put (save_at (s := s) h (off := 0x80) (by decide) (by decide) m (s.r15))
  case load =>
    exact congrArg (fun v : UInt8 => {t with ax := v.toNat})
      (load (p := prev s.r8) h m s.base.m.mem)
  case mask => exact congrArg (fun v => {t with si := v}) (mask_at (s := s) h m)
  case loadBP => exact congrArg (fun v : Nat => {t with bp := v % 2^64}) (read_at (s := s) h m)
  case ret =>
    exact congrArg (fun v : Nat => {t with pc := v % 2^64, sp := (s.sp+8)%2^64})
      (ret_at (s := s) h m)
  -- Share the wrapping result before reducing projections of updated records.
  case reserve =>
    have eq : ∃ v : Nat,
        act st d .reserve k s = {s with pc := s.pc+k, sp := v, zf := v == 0} ∧
        act st d .reserve k (overlay m s) = {overlay m s with pc := s.pc+k, sp := v, zf := v == 0} :=
      ⟨(s.sp+2^64-0x88)%2^64, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  case address8 =>
    have eq : ∃ v : Nat,
        act st d .address8 k s = {s with pc := s.pc+k, r8 := v} ∧
        act st d .address8 k (overlay m s) = {overlay m s with pc := s.pc+k, r8 := v} :=
      ⟨(s.r10+2^64-8)%2^64, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  case dec =>
    have eq : ∃ v : Nat,
        act st d .dec k s = {s with pc := s.pc+k, cx := v, zf := v == 0} ∧
        act st d .dec k (overlay m s) = {overlay m s with pc := s.pc+k, cx := v, zf := v == 0} :=
      ⟨(s.cx+2^32-1)%2^32, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  all_goals rfl

theorem step_eq {s : S} (a : s.pc = 0x11e428 ∨ Access s) (st d : Status) (m : Bytes) :
    step st d (overlay m s) = (step st d s).map (overlay m) := by
  have ports (op : Op) : port (overlay m s) op = port s op := by cases op <;> rfl
  unfold step
  rw [show (overlay m s).pc = s.pc from rfl]
  split
  · rfl
  next hn =>
    have ok := a.resolve_left (fun e => hn (.inl e))
    rw [show (overlay m s).base.m.mem = fill m s.base.m.mem from rfl, site ok.lo ok.hi]
    cases e : fetch s.base.m.mem s.pc with
    | none => rfl
    | some pair =>
      obtain ⟨op,k⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some, ports, action (ok.data e)]
      split <;> rfl

#print axioms action
#print axioms step_eq
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
