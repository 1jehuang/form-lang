import FormLang.Architecture.ServicePilotIDT

/-! Pilot common entry through the branch to dispatch or CALL end_service.
PUSH uses the native step model. The remaining fixed templates project only
comparisons, trace check, EOI intent and budget, not scratch registers, CALL
stack traffic or device response. Assume permitted identity accesses, successful
CALL/RET for a matching trace and no intervening writes. Unlike the paired
handler, end_service does not return to the dispatcher in this fixture. -/
namespace FormLang.Architecture.ServicePilotHandler
open Backend.X64 BootInterrupt BootPair BootGate

/-- Relocate three JNEs to failed, and the trace and end_service calls. -/
def code : ByteArray := Id.run do
  let mut a := PairedImage.interruptBytes.extract 22 228
  for (next,target) in [(0x100246,0x100629),(0x100275,0x100629),(0x100282,0x100629),
      (0x100295,0x100506),(0x100307,0x10051d)] do
    for j in [0:4] do
      a := a.set! (next - 0x100239 - 4 + j) (UInt8.ofNat ((target-next) / 256^j))
  return a

def traceBytes : ByteArray := ⟨#[0x48,0x8b,4,0x25,0,0x70,0x11,0,0x48,0x39,0x84,0x24,
  0x80,0,0,0,0x0f,0x85,0x0d,1,0,0,0xc3]⟩

def check (b : ByteArray) := b.extract 0x1239 0x1307 == code &&
  b.extract 0x1506 0x151d == traceBytes &&
  b.extract 0x1246 0x125d == PairedImage.interruptBytes.extract 35 58

theorem pushes {b : ByteArray} (ok : check b) :
    encodeAll (regs.map .push) = .ok (b.extract 0x1246 0x125d) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2,show PairedImage.interruptBytes.extract 35 58 =
    (⟨(Backend.X64Trap.bytes (Backend.X64Trap.save Backend.X64Trap.bootRegs)).toArray⟩ : ByteArray)
    by decide +kernel]
  rfl

inductive Destination where | failed | dispatch | retire deriving DecidableEq

structure Result where
  dest : Destination
  eoi : Bool
  remaining : Nat

def branch (vec expected budget : Nat) (validFrame : Bool) : Result :=
  if vec = 32 then
    ⟨if dec budget = 0 then .retire else if validFrame then .dispatch else .retire, true, dec budget⟩
  else if vec ≠ expected then ⟨.failed,false,budget⟩
  else ⟨if vec = 128 && validFrame then .dispatch else .retire,false,budget⟩

def handle (b : ByteArray) (x : XSt) : Option Result := do
  guard (check b)
  guard (x.m.mem (x.r RSP + 24) == 0x23)
  let y := save x
  let job := y.m.mem current
  guard (y.r RSP == job + 0x3f50)
  guard (y.m.cr3 == y.m.mem (job+8))
  return branch (y.m.mem (y.r RSP+120)) (y.m.mem 0x117000) (y.m.mem (job+40))
    (continuation y.m.mem (y.r RSP))

theorem incoming {b : ByteArray} (ok : check b) {x : XSt} (h : Incoming x false) :
    Saved x (save x) false ∧ handle b x = some (branch (x.m.mem (x.r RSP))
      (x.m.mem 0x117000) (x.m.mem (token false+40))
      (valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16)))) := by
  have good := save_correct h
  refine ⟨good,?_⟩
  unfold handle
  generalize save x = y at good ⊢
  have expected : y.m.mem 0x117000 = x.m.mem 0x117000 := by
    have e := good.fields (0x117000 - (frame false+120))
    rw [h.sp] at e
    exact e
  have vec : y.m.mem (frame false+120) = x.m.mem (x.r RSP) := good.fields 0
  simp only [ok,h.cs,good.active,good.sp,good.cr3,good.budget,vec,expected,continuation,beq_self_eq_true,
    show (frame false == token false + 0x3f50) = true by decide,
    show y.m.mem (frame false+168) = _ from good.fields 48,
    show y.m.mem (frame false+160) = _ from good.fields 40,
    show y.m.mem (frame false+136) = _ from good.fields 16]
  rfl

/-- From a selected gate to the saved registers and the branch decision.
The vector comes from the decoded stub, not from the expected-vector word. -/
theorem delivered {b : ByteArray} (ok : check b) (idt : ServicePilotIDT.check b)
    {s : XSt} (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (g : Gate) (u : Sys.X86Trap.St)
    (cs : u.cs = 0x23) (top : 8*u.rsp0 = 0x10d000) (gf : Nat → Nat) :
    ∃ x, ServicePilotIDT.invoke b (vector g) (BootIDT.userInt g) s u gf = some x ∧
      Saved x (save x) false ∧ handle b x = some (branch (vector g) (s.m.mem 0x117000)
        (s.m.mem (token false+40)) (valid u.ss (8*u.rsp) u.rip)) := by
  refine ⟨_,ServicePilotIDT.normalized idt g s u cs top gf,?_⟩
  obtain ⟨saved,run⟩ := incoming ok (installed ctx root peer (trap g u gf)).1
  refine ⟨saved,?_⟩
  rw [run]
  simp [install,trap,XSt.r,X86.upd,current,show frame false = 0x10cf50 by decide,token]

/-- The timer bypasses the trace check. Zero is excluded because DEC wraps. -/
theorem tick (expected n : Nat) (pos : 0 < n) (bound : n < W64) (safe : Bool) :
    branch 32 expected n safe =
      ⟨if 1 < n ∧ safe then .dispatch else .retire,true,n-1⟩ := by
  have sub := (timer pos bound safe).1
  by_cases one : n = 1
  · subst n; simp [branch,sub]
  · simp [branch,sub,show n-1 ≠ 0 by omega,show 1 < n by omega]

theorem mismatch {v expected : Nat} (sync : v ≠ 32) (bad : v ≠ expected) (n : Nat) (safe : Bool) :
    branch v expected n safe = ⟨.failed,false,n⟩ := by simp [branch,sync,bad]

theorem normal_exit (n : Nat) (safe : Bool) :
    branch 129 129 n safe = ⟨.retire,false,n⟩ := by simp [branch]

end FormLang.Architecture.ServicePilotHandler
