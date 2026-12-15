import FormLang.Architecture.ServicePilotCallerReady

/-! Trusted supervisor setup at `enter_guest` on the loaded pilot. Starting with
arbitrary RAM and registers, project the ingress word stores, expected vector,
CALL return slot and SysV live-ins. This is not execution of the C caller or a
proof of translation or successful stores. No prior payload, vector or return
slot contents are required, and unused arena words are not written. -/
namespace FormLang.Architecture.ServicePilotLoadedRequest
open Backend.X64
open BootByteWalk (Bytes word)
open BootPair (token)
open ServicePilotFrame (DeviceAt arena)
open ServicePilotLoadedRun (loadedSt load cold pilot_segments)
open ServicePilotWitnessElf (pilot)
open Sys.KService (Request)
open Sys.KInvoke (loadCode)

/-- One physical word per code byte, in increasing address order. -/
private def putCode (x : XSt) (base : Nat) (code : List UInt8) : Nat → XSt
  | 0 => x
  | n+1 => (putCode x base code n).setM (base + 8*n) (loadCode code n)

private theorem putCode_before (x : XSt) (base : Nat) (code : List UInt8) (n a : Nat)
    (lt : a < base) : (putCode x base code n).m.mem a = x.m.mem a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putCode, setM_mem, X86.upd, ite_eq_right (by omega), ih]

private theorem putCode_at (x : XSt) (base : Nat) (code : List UInt8) (n j : Nat)
    (hj : j < n) : (putCode x base code n).m.mem (base + 8*j) = loadCode code j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [putCode, setM_mem, X86.upd]
    by_cases last : j = n
    · subst j; rw [ite_eq_left rfl]
    · rw [ite_eq_right (by omega)]; exact ih (by omega)

/-- Ingress writes at the physical device offset. RSI instead holds the
word pointer, whose correspondence follows from `DeviceAt.bounds`. -/
def caller (ram : Bytes) (x : XSt) (q : Request) (dt sp ret : Nat) : XSt :=
  let y := putCode (loadedSt pilot x ram) (dt + 608) q.code q.code.length
  let y := (y.setM 0x117000 129).setM sp ret
  let y := (y.set 7 q.input.toNat).set 6 (arena dt)
  ((y.set 2 q.code.length).set 1 q.code.length).set RSP sp

structure Input (y : XSt) (q : Request) (dt stack ret : Nat) : Prop where
  loaded : ServicePilotOnly.Loaded pilot y
  peer : y.m.mem (token false + 16) = token true
  vector : y.m.mem 0x117000 = 129
  arg : y.r 7 = q.input.toNat
  ptr : y.r 6 = arena dt
  len : y.r 2 = q.code.length
  gas : y.r 1 = q.code.length
  sp : y.r RSP = stack
  ra : y.m.mem stack = ret
  payload : ∀ j, j < q.code.length → y.m.mem (8*y.r 6 + 8*j) = loadCode q.code j

/-- Every bounded request has a caller state on the actual PT_LOAD image.
The table cells, A record and peer are inherited, not staged as inputs. -/
theorem staged (ram : Bytes) (x : XSt) (q : Request) (dt sp ret : Nat)
    (dev : DeviceAt dt) (small : q.code.length ≤ 256)
    (lo : 0x117020 + 112 ≤ sp) (hi : sp + 8 ≤ 0x11b020) :
    Input (caller ram x q dt sp ret) q dt sp ret := by
  have read (a : Nat) : (caller ram x q dt sp ret).m.mem a =
      if a = sp then ret else if a = 0x117000 then 129 else
      (putCode (loadedSt pilot x ram) (dt + 608) q.code q.code.length).m.mem a := rfl
  have lower := dev.lower
  have keep (a : Nat) (ha : a < 0x117000) :
      (caller ram x q dt sp ret).m.mem a = word (load pilot ram) a := by
    rw [read, ite_eq_right (by omega), ite_eq_right (by omega),
      putCode_before _ _ _ _ _ (by omega)]
    rfl
  have ptr : (caller ram x q dt sp ret).r 6 = arena dt := rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl, ptr, rfl, rfl, rfl, ?_, ?_⟩
  · intro a h
    have := ServicePilotTableRun.cell_range h
    rw [keep a (by omega)]
    exact cold pilot_segments ram a (by omega) (by omega)
  · rw [keep _ (by decide)]
    exact cold pilot_segments ram _ (by decide) (by decide)
  · rw [keep _ (by decide)]
    exact ServicePilotCallerReady.peer_loaded ram
  · rw [read, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [read, ite_eq_left rfl]
  · intro j hj
    rw [ptr, (dev.bounds j (Nat.lt_of_lt_of_le hj small)).1, read,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact putCode_at _ _ _ _ _ hj

end FormLang.Architecture.ServicePilotLoadedRequest
