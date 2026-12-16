import FormLang.Architecture.ServiceResidentSubmitRun
import FormLang.Architecture.ServiceResidentInterleaveMask

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Nonce.Shared (backing fill blend)
open Enroll.Fabric (overlay)
open BootByteWalk (Bytes)

private theorem coveredSubmit {p : Nat} (h : 0x11af88 ≤ p ∧ p < 0x11e810 ∨
    0x600400 ≤ p ∧ p < 0x600600) : Safe p := by
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private theorem fetch_overlay {pc : Nat} (h : site pc) (m : BootByteWalk.Bytes) (p : Prime.Mem) :
    fetch (fill m p) pc = fetch p pc := by
  unfold fetch ServiceLoader.block
  apply congrArg decode
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  unfold site at h
  rw [Nonce.Shared.fill_safe _ _ _ (coveredSubmit (p := pc+i.val-(pc+i.val)%8) (by omega))]

private theorem rowSafe {p : Nat} (h : row p) : Safe (cell p) := by
  unfold row at h
  apply coveredSubmit
  unfold cell
  omega

private theorem store_overlay {p : Nat} (h : row p) (m : BootByteWalk.Bytes) (v : XSt) (b : UInt8) :
    store (backing m v) p b = backing m (store v p b) := by
  simp only [store, backing, XSt.setM, Nonce.Shared.fill_safe _ _ _ (rowSafe h),
    Nonce.Shared.fill_upd _ _ (rowSafe h)]

private theorem byte_overlay {p : Nat} (h : row p) (m : BootByteWalk.Bytes) (v : XSt) :
    Scrub.Low.byte (backing m v) p = Scrub.Low.byte v p := by
  simp only [Scrub.Low.byte, backing, Nonce.Shared.fill_safe _ _ _ (rowSafe h)]

private theorem setM_overlay {p : Nat} (h : Safe p) (m : BootByteWalk.Bytes) (v : XSt) (n : Nat) :
    (backing m v).setM p n = backing m (v.setM p n) := by
  simp only [backing, XSt.setM, Nonce.Shared.fill_upd _ _ h]

private theorem dec_overlay (s : S) (st d : Status) (k : Nat) (m : BootByteWalk.Bytes) :
    act st d .dec k (overlay m s) = overlay m (act st d .dec k s) := by
  -- Keep the shared decrement symbolic during record comparison.
  have eq : ∃ v : Nat,
      act st d .dec k s = {s with pc := s.pc+k, si := v, zf := v == 0, cf := s.si%2^32 == 0} ∧
      act st d .dec k (overlay m s) =
        {overlay m s with pc := s.pc+k, si := v, zf := v == 0, cf := s.si%2^32 == 0} :=
    ⟨(s.si+2^32-1)%2^32, rfl, rfl⟩
  obtain ⟨v,a,b⟩ := eq
  rw [a,b]
  rfl

private theorem act_overlay {s : S} {op : Op} (h : Permit s op) (st d : Status)
    (k : Nat) (m : BootByteWalk.Bytes) : act st d op k (overlay m s) = overlay m (act st d op k s) := by
  let t := overlay m {s with pc := s.pc+k}
  cases op
  case je | jne | jae | ja | input =>
    dsimp only [act]
    rw [apply_ite (overlay m)]
    rfl
  case call b n =>
    have safe : Safe (before s.sp 8) := by rw [show s.sp = 0x11af90 from h]; decide
    exact congrArg (fun v => {t with pc := Enroll.jump t.pc b n, sp := before s.sp 8, base := v})
      (setM_overlay safe m s.base (t.pc%2^64))
  case flag =>
    simp only [Permit] at h
    exact congrArg (fun v => {t with base := v})
      (setM_overlay (coveredSubmit (.inr ⟨h.1,h.2.1⟩)) m s.base 1)
  case publish =>
    exact congrArg (fun v => {t with base := v}) (store_overlay (p := before s.di 3) h m s.base 1)
  case low | high | payload =>
    simp only [Permit] at h
    exact congrArg (fun v => {t with base := v}) (store_overlay h m s.base s.ax.toUInt8)
  case tag =>
    exact congrArg (fun v : Nat => {t with zf := v == 0, cf := false})
      (byte_overlay (p := before s.di 3) h m s.base)
  case reload =>
    exact congrArg (fun v => {t with dx := v}) (byte_overlay (p := before s.di 2) h m s.base)
  case dec => exact dec_overlay s st d k m
  all_goals rfl

/-- Exterior overlay commutes with the fixed 64-bit resident packet step. -/
theorem step_overlay {s : S} (a : Access s) (st d : Status) (m : BootByteWalk.Bytes) :
    step st d (overlay m s) = (step st d s).map (overlay m) := by
  have ports (op : Op) : port (overlay m s) op = port s op := by cases op <;> rfl
  unfold step
  rw [show (overlay m s).pc = s.pc from rfl]
  split
  · rfl
  · rw [show (overlay m s).base.m.mem = fill m s.base.m.mem from rfl, fetch_overlay a.location]
    cases e : fetch s.base.m.mem s.pc with
    | none => rfl
    | some pair =>
      obtain ⟨op,k⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some, ports, act_overlay (a.data e)]
      split <;> rfl

#print axioms step_overlay
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
