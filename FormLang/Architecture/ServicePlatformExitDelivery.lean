import FormLang.Architecture.ServicePlatformExitLive
import FormLang.Architecture.ServicePlatformExitSafe

/-! Delivery from the checked post-store continuation. Only the hardware
frame and the two stub pushes modify RAM. The marked low walk is taken
*after* the hardware pushes, using the same rejoined A root. -/
namespace FormLang.Architecture.ServicePlatformExitDelivery
open Backend.X64 BootByteWalk
open Sys.X86Trap (St cpl)
open ServicePlatformIntRun (Event)
open ServicePlatformIntFrame
open ServicePlatformFirstData (replace)
open ServicePlatformExitRun
open ServicePlatformExitLive (Live)

variable {initial ram m : Bytes} {s : XSt} {u : St}

private theorem prior (l : Live ram u s m) :
    source u s 0x200044 m = BootGate.prior (replace s m) false (user u s 0x200044) := by
  have eq : (fun j => word m (8*j)) =
      (BootGate.prior (replace s m) false (user u s 0x200044)).mem := by
    funext j
    change word m (8*j) = if 8*j = 0x101128 then 0x109000 else word m (8*j)
    split
    · next e => rw [e,l.current]
    · rfl
  have stack : word m (0x1010c0+4) / 8 = u.rsp0 := by
    change word m 0x1010c4 / 8 = _
    rw [l.tss]; have := l.top; omega
  unfold source BootTSS.fromBytes
  rw [eq,stack]
  rfl

theorem run (h : ServicePlatform.Handoff initial ram) (l : Live ram u s m) (gf : Nat → Nat) :
    deliver u s 0x200044 m gf = some (event u s m gf) := by
  have fetched : ServicePlatformIntStub.exitAt .a
      (Sys.X86Trap.deliver 0x100232 gf (source u s 0x200044 m)).rip
      (hardware m (source u s 0x200044 m)) =
      some (129,0x100239,hardware m (user u s 0x200044)) := by
    have a := ServicePlatformIntStub.exit_fetch .a h
      (hardware_tables (u := user u s 0x200044) l.tables l.top).valid
      (fun a lo hi => (hardware_off m (u := user u s 0x200044) l.top a (by omega)).trans
        (l.code a lo hi))
    rw [ServicePlatformIntMarks.commute m (u := user u s 0x200044) l.top,l.marked] at a
    rw [prior l]
    exact a
  simp only [deliver,l.root,l.cpl,l.stack,l.cs,l.ss,l.target,l.tss,and_self,guard,↓reduceIte,
    pure,Option.bind_eq_bind,Option.bind_some,fetched]
  rw [prior l]
  rfl

def model (u : St) (s : XSt) (m : Bytes) (gf : Nat → Nat) :=
  BootInterrupt.install (replace s m) false (BootGate.trap .exit (user u s 0x200044) gf)

structure Normal (u : St) (s : XSt) (m : Bytes) (gf : Nat → Nat) (e : Event) : Prop where
  kernel : cpl e.trap = 0
  pc : e.trap.rip = 0x100239
  stack : 8*e.trap.rsp = 0x10cfc8
  regs : (e.kernel s).m.reg = (model u s m gf).m.reg
  df : (e.kernel s).df = (model u s m gf).df
  aligned : ∀ a, a%8 = 0 → (e.kernel s).m.mem a = (model u s m gf).m.mem a
  frame : e.ram = exited m (user u s 0x200044)
  tables : ServicePlatformUserTables.Tables e.ram

private theorem small (s : XSt) : flags s < 2^64 := by
  unfold flags
  cases s.cf <;> cases s.zf <;> cases s.df <;> decide

theorem normalized (l : Live ram u s m) (gf : Nat → Nat) :
    Normal u s m gf (event u s m gf) := by
  obtain ⟨_,kernel,pc,same⟩ := BootGate.normalized (i := false) (u := user u s 0x200044)
    l.cs l.top (replace s m) .exit gf
  have sp : 8*(s.r RSP / 8) < 2^64 := by rw [l.stack]; decide
  have ss : u.ss < 2^64 := by rw [l.ss]; decide
  have mem := exit_words false (u := user u s 0x200044) l.cs (show 0x200044 < 2^64 by decide)
    (small s) sp ss l.top l.current s gf
  have regs := congrArg (fun y : XSt => y.m.reg) same
  have df := congrArg XSt.df same
  refine ⟨kernel,pc,?_,regs,df,mem,rfl,
    exit_tables_at false (u := user u s 0x200044) l.tables l.top⟩
  change 8*(u.rsp0-5-1-1) = _
  have := l.top; omega

#print axioms run
#print axioms normalized
end FormLang.Architecture.ServicePlatformExitDelivery
