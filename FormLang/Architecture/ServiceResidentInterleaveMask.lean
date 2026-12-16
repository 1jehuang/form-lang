import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

private theorem maskCovered {p : Nat}
    (h : 0x11afcc ≤ p ∧ p < 0x11e4cc) :
    Safe (p - p % 8) := by
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private theorem maskFetch {pc : Nat} (lo : 0x11e428 ≤ pc) (hi : pc < 0x11e4c0)
    (m : Bytes) (p : Prime.Mem) : Mask.fetch (fill m p) pc = Mask.fetch p pc := by
  unfold Mask.fetch ServiceLoader.block
  apply congrArg Mask.decode
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [Nonce.Shared.fill_safe _ _ _ (maskCovered (p := pc + i.val) (by omega))]

private theorem maskStore {p : Nat} (addr : p = 0x11afce ∨ p = 0x11afcf)
    (m : Bytes) (v : XSt) (b : UInt8) :
    ServiceResidentPacked.store (backing m v) p b = backing m (ServiceResidentPacked.store v p b) := by
  have safe : Safe (cell p) := maskCovered (p := p) (by omega)
  simp only [ServiceResidentPacked.store, backing, XSt.setM, Nonce.Shared.fill_safe _ _ _ safe,
    Nonce.Shared.fill_upd _ _ safe]

private theorem maskPush {s : S} (h : s.sp = 0x11af90) (m : Bytes) (v : Nat) :
    (overlay m s).base.setM ((s.sp+2^64-8)%2^64) v =
      backing m (s.base.setM ((s.sp+2^64-8)%2^64) v) := by
  have safe : Safe ((s.sp+2^64-8)%2^64) := by rw [h]; decide
  simp only [overlay, backing, XSt.setM, Nonce.Shared.fill_upd _ _ safe]

private theorem maskPop {s : S} (h : s.sp = 0x11af90) (m : Bytes) (off : Nat)
    (hi : off ≤ 0x80) : Mask.slot (overlay m s) off = Mask.slot s off := by
  have safe : Safe ((s.sp+off)%2^64) := by
    rw [h, Nat.mod_eq_of_lt (by omega)]
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  simp only [Mask.slot, overlay, backing, Nonce.Shared.fill_safe _ _ _ safe]

private theorem maskLoad {s : S} (h : s.sp = 0x11af90) (m : Bytes) :
    Enroll.maskAt (overlay m s).base.m.mem ((s.sp+0x3e)%2^64) =
      Enroll.maskAt s.base.m.mem ((s.sp+0x3e)%2^64) := by
  simp only [Enroll.maskAt, overlay, backing, h, Nonce.Shared.image, blend]
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]

private theorem maskAct {s : S} {op : Mask.Op} (h : Mask.Permit s op) (st d : Status)
    (k : Nat) (m : Bytes) : Mask.act st d op k (overlay m s) = overlay m (Mask.act st d op k s) := by
  let t := overlay m {s with pc := s.pc+k}
  cases op
  case je | jne | input => simp only [Mask.act, apply_ite (overlay m)]; rfl
  case call b n =>
    exact congrArg (fun v => {t with pc := Enroll.jump t.pc b n, sp := (s.sp+2^64-8)%2^64, base := v})
      (maskPush (s := s) h m (t.pc%2^64))
  case store =>
    exact congrArg (fun v => {t with base := v})
      (maskStore (p := Enroll.prev s.bp) h m s.base s.ax.toUInt8)
  case load => exact congrArg (fun v => {t with bp := v}) (maskLoad (s := s) h m)
  case ret =>
    exact congrArg (fun v : Nat => {t with pc := v % 2^64, sp := (s.sp+8)%2^64})
      (Enroll.Fabric.ret_at (s := s) h m)
  case pop3 => simp only [Mask.act, maskPop (s := s) h m 0x58 (by decide)]; rfl
  case pop5 => simp only [Mask.act, maskPop (s := s) h m 0x60 (by decide)]; rfl
  case pop12 => simp only [Mask.act, maskPop (s := s) h m 0x68 (by decide)]; rfl
  case pop13 => simp only [Mask.act, maskPop (s := s) h m 0x70 (by decide)]; rfl
  case pop14 => simp only [Mask.act, maskPop (s := s) h m 0x78 (by decide)]; rfl
  case pop15 => simp only [Mask.act, maskPop (s := s) h m 0x80 (by decide)]; rfl
  case dec =>
    have eq : ∃ v : Nat,
        Mask.act st d .dec k s = {s with pc := s.pc+k, si := v, zf := v == 0} ∧
        Mask.act st d .dec k (overlay m s) = {overlay m s with pc := s.pc+k, si := v, zf := v == 0} :=
      ⟨(s.si+2^32-1)%2^32, rfl, rfl⟩
    obtain ⟨v,a,b⟩ := eq
    rw [a,b]
    rfl
  all_goals rfl

/-- Overlay commutation for the fixed 64-bit resident mask projection. -/
theorem mask_step {s : S} (a : Mask.Access s) (st d : Status) (m : Bytes) :
    Mask.step st d (overlay m s) = (Mask.step st d s).map (overlay m) := by
  have ports (op : Mask.Op) : Mask.port (overlay m s) op = Mask.port s op := by cases op <;> rfl
  unfold Mask.step
  rw [show (overlay m s).pc = s.pc from rfl]
  split
  · rfl
  · rw [show (overlay m s).base.m.mem = fill m s.base.m.mem from rfl, maskFetch a.lo a.hi]
    cases e : Mask.fetch s.base.m.mem s.pc with
    | none => rfl
    | some pair =>
      obtain ⟨op,k⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some, ports, maskAct (a.data e)]
      split <;> rfl

#print axioms mask_step
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
