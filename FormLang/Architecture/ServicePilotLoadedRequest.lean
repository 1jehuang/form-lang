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
def place (x : XSt) (q : Request) (dt sp ret : Nat) : XSt :=
  let y := (putCode x (dt + 608) q.code q.code.length).setM sp ret
  let y := (y.set 7 q.input.toNat).set 6 (arena dt)
  ((y.set 2 q.code.length).set 1 q.code.length).set RSP sp

/-- Only the load and supervisor's normal-vector selection are one-time
operations. Repeated calls use place directly on the last returned memory. -/
def initial (ram : Bytes) (x : XSt) := (loadedSt pilot x ram).setM 0x117000 129

def caller (ram : Bytes) (x : XSt) (q : Request) (dt sp ret : Nat) : XSt :=
  place (initial ram x) q dt sp ret

structure Placed (x : XSt) (q : Request) (dt sp ret : Nat) : Prop where
  below : ∀ a, a < sp → (place x q dt sp ret).m.mem a = x.m.mem a
  outside : ∀ a, a ≠ sp → (a < dt+608 ∨ dt+608+8*q.code.length ≤ a) →
    (place x q dt sp ret).m.mem a = x.m.mem a
  arg : (place x q dt sp ret).r 7 = q.input.toNat
  ptr : (place x q dt sp ret).r 6 = arena dt
  len : (place x q dt sp ret).r 2 = q.code.length
  gas : (place x q dt sp ret).r 1 = q.code.length
  stack : (place x q dt sp ret).r RSP = sp
  ra : (place x q dt sp ret).m.mem sp = ret
  payload : ∀ j, j < q.code.length →
    (place x q dt sp ret).m.mem (8*(place x q dt sp ret).r 6 + 8*j) = loadCode q.code j

private theorem putCode_after (x : XSt) (base : Nat) (code : List UInt8) (n a : Nat)
    (bound : base+8*n ≤ a) : (putCode x base code n).m.mem a = x.m.mem a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putCode,setM_mem,X86.upd,ite_eq_right (by omega),ih (by omega)]

theorem placed (x : XSt) (q : Request) (dt sp ret : Nat)
    (dev : DeviceAt dt) (small : q.code.length ≤ 256) (hi : sp+8 ≤ 0x11b020) :
    Placed x q dt sp ret := by
  have read (a : Nat) : (place x q dt sp ret).m.mem a =
      if a = sp then ret else (putCode x (dt+608) q.code q.code.length).m.mem a := rfl
  have lower := dev.lower
  have ptr : (place x q dt sp ret).r 6 = arena dt := rfl
  refine ⟨?_,?_,rfl,ptr,rfl,rfl,rfl,?_,?_⟩
  · intro a ha
    rw [read,ite_eq_right (by omega),putCode_before _ _ _ _ _ (by omega)]
  · intro a ne h
    rw [read,ite_eq_right ne]
    exact h.elim (putCode_before _ _ _ _ _) (putCode_after _ _ _ _ _)
  · rw [read,ite_eq_left rfl]
  · intro j hj
    rw [ptr,(dev.bounds j (Nat.lt_of_lt_of_le hj small)).1,read,ite_eq_right (by omega)]
    exact putCode_at _ _ _ _ _ hj

theorem initial_loaded (ram : Bytes) (x : XSt) :
    ServicePilotOnly.Loaded pilot (initial ram x) ∧
    (initial ram x).m.mem (token false+16) = token true ∧
    (initial ram x).m.mem 0x117000 = 129 := by
  have keep (a : Nat) (ha : a < 0x117000) :
      (initial ram x).m.mem a = word (load pilot ram) a := ite_eq_right (by omega)
  refine ⟨⟨?_,?_⟩,?_,rfl⟩
  · intro a h
    have := ServicePilotTableRun.cell_range h
    rw [keep a (by omega)]
    exact cold pilot_segments ram a (by omega) (by omega)
  · rw [keep _ (by decide)]
    exact cold pilot_segments ram _ (by decide) (by decide)
  · rw [keep _ (by decide)]
    exact ServicePilotCallerReady.peer_loaded ram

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
  have p := placed (initial ram x) q dt sp ret dev small hi
  obtain ⟨loaded,peer,vec⟩ := initial_loaded ram x
  have tk : token false = 0x109000 := rfl
  refine ⟨⟨?_,(p.below _ (by omega)).trans loaded.2⟩,(p.below _ (by omega)).trans peer,
    (p.below _ (by omega)).trans vec,p.arg,p.ptr,p.len,p.gas,p.stack,p.ra,p.payload⟩
  intro a h
  have := ServicePilotTableRun.cell_range h
  exact (p.below a (by omega)).trans (loaded.1 a h)

end FormLang.Architecture.ServicePilotLoadedRequest
