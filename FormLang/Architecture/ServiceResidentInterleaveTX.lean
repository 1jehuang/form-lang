import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

private theorem send_byte {p : Nat}
    (h : (0x1007ce ≤ p ∧ p < 0x1007d2) ∨ (0x11b400 ≤ p ∧ p < 0x11b408) ∨
      (0x11e989 ≤ p ∧ p < 0x11ec24)) (m : Bytes) (c : Prime.Mem) :
    Prime.image (fill m c) p = Prime.image c p := by
  have safe : Safe (p - p % 8) := by
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  unfold Prime.image
  rw [Nonce.Shared.fill_safe _ _ _ safe]

private theorem send_fetch {pc : Nat} (h : Site pc) (m : Bytes) (c : Prime.Mem) :
    fetch (fill m c) pc = fetch c pc := by
  unfold fetch ServiceLoader.block
  apply congrArg decode
  apply congrArg List.ofFn
  funext i
  unfold Site at h
  exact send_byte (p := pc + i.val) (.inr (.inr (by omega))) m c

private theorem send_act {s : S} {op : Op} (h : Permit s op) (st : Status) (k : Nat) (m : Bytes) :
    act st op k (overlay m s) = overlay m (act st op k s) := by
  let t := overlay m {s with pc := s.pc+k}
  cases op
  case je | jne => simp only [act, apply_ite (overlay m)]; rfl
  case load =>
    exact congrArg (fun v : UInt8 => {t with ax := v.toNat})
      (send_byte (p := Enroll.prev s.si) (Or.imp_right Or.inl h) m s.base.m.mem)
  -- Share wrapping results before comparing the updated records.
  case dec =>
    have eq : ∃ v : Nat,
        act st .dec k s = {s with pc := s.pc+k, di := v, zf := v == 0} ∧
        act st .dec k (overlay m s) = {overlay m s with pc := s.pc+k, di := v, zf := v == 0} :=
      ⟨(s.di+2^32-1)%2^32, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  case bump =>
    have eq : ∃ v : Nat,
        act st .bump k s = {s with pc := s.pc+k, si := v, zf := v == 0} ∧
        act st .bump k (overlay m s) = {overlay m s with pc := s.pc+k, si := v, zf := v == 0} :=
      ⟨(s.si+1)%2^64, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  all_goals rfl

/-- Overlay commutes with a transmit step in the fixed 64-bit resident projection. -/
theorem send_step {s : S} (a : Done.Access s) (st : Status) (m : Bytes) :
    Done.step st (overlay m s) = (Done.step st s).map (overlay m) := by
  have ports (op : Op) : port (overlay m s) op = port s op := by cases op <;> rfl
  unfold Done.step
  rw [show (overlay m s).pc = s.pc from rfl]
  split
  · rfl
  · rw [show (overlay m s).base.m.mem = fill m s.base.m.mem from rfl, send_fetch a.code]
    cases e : fetch s.base.m.mem s.pc with
    | none => rfl
    | some pair =>
      obtain ⟨op,k⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some, ports, send_act (a.data e)]
      split <;> rfl

#print axioms send_step
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
