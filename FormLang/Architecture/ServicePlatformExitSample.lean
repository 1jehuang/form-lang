import FormLang.Architecture.ServicePlatformExitDelivery
import FormLang.Architecture.ServicePlatformExitEvidence
import FormLang.Architecture.ServicePlatformExitWarm

/-! Read the receipt *after* the live pushes. The serial model needs two
additional identity hits. Use the existing explicit warm projection only
at this boundary. The projection does not change registers or RAM. -/
namespace FormLang.Architecture.ServicePlatformExitSample
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformIntRun (Event)
open ServicePlatformExitRun (event user)
open ServicePlatformExitLive (Live)
open ServicePlatformExitDelivery (Normal model)
open ServicePlatformExitWarm (irq)

variable {ram m : Bytes} {s : XSt} {u : St} {gf : Nat → Nat} {e : Event}

/-- The entry at the common handler has the same aligned word contents
as this invocation of the installed gate, not a fresh guest exit. -/
theorem invoke {code : ByteArray} (ok : PairedImage.accept code) (l : Live ram u s m)
    (gf : Nat → Nat) : BootIDT.invoke code 129 true (ServicePlatformFirstData.replace s m)
      false (user u s 0x200044) gf = some (model u s m gf) :=
  (BootIDT.delivers ok .exit _ false _ gf).trans
    (BootGate.run_correct (i := false) (u := user u s 0x200044) ok l.cs l.top _ .exit gf)

theorem off (l : Live ram u s m) (n : Normal u s m gf e) (a : Nat)
    (sep : a < 0x10cfc8 ∨ 0x10d000 ≤ a) : e.ram a = m a := by
  rw [n.frame]
  exact ServicePlatformIntFrame.exit_off_at false m (u := user u s 0x200044) l.top a sep

structure Sample (x : XSt) : Prop where
  incoming : BootInterrupt.Incoming x false
  vector : x.m.mem (x.r RSP) = 129
  ip : x.m.mem (x.r RSP+16) = 0x200044
  metadata : BootTraceSample.Metadata x false staged
  decision : BootInterrupt.decision x false = false
  answer : ∀ ra, BootTraceSample.sample x ra = Receipt.exitFrame
    (BootReportHistory.address false) (ServiceCertificate.answer staged .a)
  data : BootExitToReset.DataHits x false

private theorem projection (k x : XSt) :
    let y := BootExitSetup.cached {k with
      m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    y.m.mem = x.m.mem ∧ y.m.reg = x.m.reg := ⟨rfl,rfl⟩

theorem view (x : XSt) : (irq x).m.mem = x.m.mem ∧ (irq x).m.reg = x.m.reg :=
  projection (BootExitContext.kernel staged false) x

private theorem lifted {x : XSt} (sp : x.r RSP = 0x10cfc8) (vec : x.m.mem 0x10cfc8 = 129)
    (ip : x.m.mem 0x10cfd8 = 0x200044) (cs : x.m.mem 0x10cfe0 = 0x23)
    (cur : x.m.mem 0x101128 = 0x109000) (root : x.m.mem 0x109008 = 0x103000)
    (other : x.m.mem 0x109010 = 0x113000) (md : BootTraceSample.Metadata x false staged)
    (ok : x.m.mem 0x107000 = 1) (v : x.m.mem 0x107008 = 42) : Sample (irq x) := by
  obtain ⟨h,d,a⟩ := ServicePlatformExitEvidence.incoming sp vec cs cur root other md ok v
  obtain ⟨inc,stop,answer,hits⟩ := ServicePlatformExitWarm.warm h d a md
  refine ⟨inc,?_,?_,?_,stop,answer,hits⟩
  · rw [inc.sp,(view x).1]; exact vec
  · rw [inc.sp,(view x).1]; exact ip
  · rw [BootTraceSample.Metadata,(view x).1]
    exact md

private theorem fields (k : XSt) (t : BootInterrupt.Trap) :
    let y := BootInterrupt.install k false t
    y.m.mem 0x10cfc8 = t.vector ∧ y.m.mem 0x10cfd8 = t.ip ∧ y.m.mem 0x10cfe0 = 0x23 := by
  simp [BootInterrupt.install,BootInterrupt.current,show BootInterrupt.frame false = 0x10cf50 by decide]

theorem sample (l : Live ram u s m) (n : Normal u s m gf e) : Sample (irq (e.kernel s)) := by
  have low (a : Nat) (b : a+8 ≤ 0x10cfc8) : (e.kernel s).m.mem a = word m a :=
    ServicePlatformYieldState.agree fun j _ _ => off l n j (by omega)
  have sp : (e.kernel s).r RSP = 0x10cfc8 := (congrFun n.regs RSP).trans rfl
  have md : BootTraceSample.Metadata (e.kernel s) false staged := by
    change ((e.kernel s).m.mem 0x109018,BitVec.ofNat 64 ((e.kernel s).m.mem 0x109020)) = _
    rw [low _ (by decide),low _ (by decide)]; exact l.metadata
  obtain ⟨vec,ip,cs⟩ := fields (ServicePlatformFirstData.replace s m)
    (BootGate.trap .exit (user u s 0x200044) gf)
  exact lifted sp ((n.aligned _ (by decide)).trans vec) ((n.aligned _ (by decide)).trans ip)
    ((n.aligned _ (by decide)).trans cs) ((low _ (by decide)).trans l.current)
    ((low _ (by decide)).trans l.record) ((low _ (by decide)).trans l.peer) md
    ((low _ (by decide)).trans l.ok) ((low _ (by decide)).trans l.value)

#print axioms invoke
#print axioms sample
end FormLang.Architecture.ServicePlatformExitSample
