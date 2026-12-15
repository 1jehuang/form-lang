import FormLang.Architecture.ServicePlatformExitLive
import FormLang.Architecture.ServicePlatformExitSafe

/-! Delivery from the checked post-store continuation. Only the hardware
frame and the two stub pushes modify RAM. The marked low walk is taken
*after* the hardware pushes, using the same rejoined root. -/
namespace FormLang.Architecture.ServicePlatformExitDelivery
open Backend.X64 BootByteWalk
open Sys.X86Trap (St cpl)
open ServicePlatformIntRun (Event)
open ServicePlatformIntFrame
open ServicePlatformFirstData (replace)
open ServicePlatformExitRun
open ServicePlatformExitLive (Live)

variable {initial ram m : Bytes} {s : XSt} {u : St}

private theorem prior {i : Bool} (l : Live ram u s m i) :
    source u s 0x200044 m = BootGate.prior (replace s m) i (user u s 0x200044) := by
  have eq : (fun j => word m (8*j)) =
      (BootGate.prior (replace s m) i (user u s 0x200044)).mem := by
    funext j
    change word m (8*j) = if 8*j = 0x101128 then BootPair.token i else word m (8*j)
    split
    · next e => rw [e,l.current]
    · rfl
  have stack : word m (0x1010c0+4) / 8 = u.rsp0 := by
    change word m 0x1010c4 / 8 = _
    rw [l.tss]; have := l.top; omega
  unfold source BootTSS.fromBytes
  rw [eq,stack]
  rfl

theorem run_at (i : Bool) (h : ServicePlatform.Handoff initial ram) (l : Live ram u s m i) (gf : Nat → Nat) :
    deliverAt i u s 0x200044 m gf = some (eventAt i u s m gf) := by
  have fetched : ServicePlatformNormalize.execute true (ServiceHandoff.jobId i)
      (Sys.X86Trap.deliver 0x100232 gf (source u s 0x200044 m)) (hardware m (source u s 0x200044 m))
      (ServicePlatformNormalize.cost true) =
      some (ServicePlatformNormalize.finish true (Sys.X86Trap.deliver 0x100232 gf (source u s 0x200044 m))
        (hardware m (user u s 0x200044))) := by
    have a := ServicePlatformNormalizeWalk.exit_at (ServiceHandoff.jobId i) h
      (hardware_tables_at i (u := user u s 0x200044) l.tables l.top).valid
      (fun a lo hi => (hardware_off_at i m (u := user u s 0x200044) l.top a
        (.inl (Nat.lt_of_lt_of_le hi (by cases i <;> decide)))).trans
        (l.code a lo hi))
    rw [ServicePlatformIntMarks.commute_at i m (u := user u s 0x200044) l.top,l.marked] at a
    rw [prior l]
    exact ServicePlatformNormalize.complete (exit := true) (gf := gf)
      (u := BootGate.prior (replace s m) i (user u s 0x200044)) (post := hardware m (user u s 0x200044)) a
  simp only [deliverAt,l.root,l.cpl,l.stack,l.cs,l.ss,l.target,l.tss,and_self,guard,↓reduceIte,
    pure,Option.bind_eq_bind,Option.bind_some,fetched]
  rw [prior l]
  rfl

theorem run (h : ServicePlatform.Handoff initial ram) (l : Live ram u s m) (gf : Nat → Nat) :
    deliver u s 0x200044 m gf = some (event u s m gf) := run_at false h l gf

def modelAt (i : Bool) (u : St) (s : XSt) (m : Bytes) (gf : Nat → Nat) :=
  BootInterrupt.install (replace s m) i (BootGate.trap .exit (user u s 0x200044) gf)

def model := modelAt false

structure Normal (u : St) (s : XSt) (m : Bytes) (gf : Nat → Nat) (e : Event) (i : Bool := false) : Prop where
  kernel : cpl e.trap = 0
  pc : e.trap.rip = 0x100239
  stack : 8*e.trap.rsp = BootInterrupt.frame i + 120
  regs : (e.kernel s).m.reg = (modelAt i u s m gf).m.reg
  df : (e.kernel s).df = (modelAt i u s m gf).df
  aligned : ∀ a, a%8 = 0 → (e.kernel s).m.mem a = (modelAt i u s m gf).m.mem a
  frame : e.ram = exited m (user u s 0x200044)
  tables : ServicePlatformUserTables.Tables e.ram

private theorem small (s : XSt) : flags s < 2^64 := by
  unfold flags
  cases s.cf <;> cases s.zf <;> cases s.df <;> decide

theorem normalized_at (i : Bool) (l : Live ram u s m i) (gf : Nat → Nat) :
    Normal u s m gf (eventAt i u s m gf) i := by
  obtain ⟨_,kernel,pc,same⟩ := BootGate.normalized (i := i) (u := user u s 0x200044)
    l.cs l.top (replace s m) .exit gf
  have sp : 8*(s.r RSP / 8) < 2^64 := by rw [l.stack]; decide
  have ss : u.ss < 2^64 := by rw [l.ss]; decide
  have mem := exit_words i (u := user u s 0x200044) l.cs (show 0x200044 < 2^64 by decide)
    (small s) sp ss l.top l.current s gf
  have regs := congrArg (fun y : XSt => y.m.reg) same
  have df := congrArg XSt.df same
  refine ⟨kernel,pc,?_,regs,df,mem,rfl,
    exit_tables_at i (u := user u s 0x200044) l.tables l.top⟩
  change 8*(u.rsp0-5-1-1) = _
  have := l.top
  unfold BootInterrupt.frame BootWrapped.stack
  omega

theorem normalized (l : Live ram u s m) (gf : Nat → Nat) :
    Normal u s m gf (event u s m gf) := normalized_at false l gf

#print axioms run_at
#print axioms normalized_at
#print axioms run
#print axioms normalized
end FormLang.Architecture.ServicePlatformExitDelivery
