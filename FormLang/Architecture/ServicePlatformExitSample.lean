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
open ServicePlatformExitRun (user)
open ServicePlatformExitLive (Live)
open ServicePlatformExitDelivery (Normal model modelAt)
open ServicePlatformExitWarm (irq irqAt)
open BootPair (token)
open ServiceHandoff (jobId)

variable {ram m : Bytes} {s : XSt} {u : St} {gf : Nat → Nat} {e : Event}

/-- The entry at the common handler has the same aligned word contents
as this invocation of the installed gate, not a fresh guest exit. -/
theorem invoke_at (i : Bool) {code : ByteArray} (ok : PairedImage.accept code) (l : Live ram u s m i)
    (gf : Nat → Nat) : BootIDT.invoke code 129 true (ServicePlatformFirstData.replace s m)
      i (user u s 0x200044) gf = some (modelAt i u s m gf) :=
  (BootIDT.delivers ok .exit _ i _ gf).trans
    (BootGate.run_correct (i := i) (u := user u s 0x200044) ok l.cs l.top _ .exit gf)

theorem off_at (i : Bool) (l : Live ram u s m i) (n : Normal u s m gf e i) (a : Nat)
    (sep : a < BootInterrupt.frame i + 120 ∨ token i + 16384 ≤ a) : e.ram a = m a := by
  rw [n.frame]
  exact ServicePlatformIntFrame.exit_off_at i m (u := user u s 0x200044) l.top a sep

theorem invoke {code : ByteArray} (ok : PairedImage.accept code) (l : Live ram u s m)
    (gf : Nat → Nat) : BootIDT.invoke code 129 true (ServicePlatformFirstData.replace s m)
      false (user u s 0x200044) gf = some (model u s m gf) := invoke_at false ok l gf

theorem off (l : Live ram u s m) (n : Normal u s m gf e) (a : Nat)
    (sep : a < 0x10cfc8 ∨ 0x10d000 ≤ a) : e.ram a = m a := off_at false l n a sep

structure Sample (x : XSt) (i : Bool := false) : Prop where
  incoming : BootInterrupt.Incoming x i
  vector : x.m.mem (x.r RSP) = 129
  ip : x.m.mem (x.r RSP+16) = 0x200044
  metadata : BootTraceSample.Metadata x i staged
  decision : BootInterrupt.decision x i = false
  answer : ∀ ra, BootTraceSample.sample x ra = Receipt.exitFrame
    (BootReportHistory.address i) (ServiceCertificate.answer staged (jobId i))
  data : BootExitToReset.DataHits x i

private theorem projection (k x : XSt) :
    let y := BootExitSetup.cached {k with
      m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    y.m.mem = x.m.mem ∧ y.m.reg = x.m.reg := ⟨rfl,rfl⟩

theorem view_at (i : Bool) (x : XSt) : (irqAt i x).m.mem = x.m.mem ∧ (irqAt i x).m.reg = x.m.reg :=
  projection (BootExitContext.kernel staged i) x

theorem view (x : XSt) : (irq x).m.mem = x.m.mem ∧ (irq x).m.reg = x.m.reg :=
  view_at false x

private theorem lifted (i : Bool) {x : XSt} (sp : x.r RSP = BootInterrupt.frame i + 120)
    (vec : x.m.mem (BootInterrupt.frame i + 120) = 129) (ip : x.m.mem (BootInterrupt.frame i + 136) = 0x200044)
    (cs : x.m.mem (BootInterrupt.frame i + 144) = 0x23) (cur : x.m.mem 0x101128 = token i)
    (root : x.m.mem (token i + 8) = Sys.KBootPages.root (jobId i) * 4096)
    (other : x.m.mem (token i + 16) = token (!i)) (md : BootTraceSample.Metadata x i staged)
    (ok : x.m.mem (BootTraceSample.physical i) = 1)
    (v : x.m.mem (BootTraceSample.physical i + 8) = ServicePlatformShimReturn.answer (jobId i)) :
    Sample (irqAt i x) i := by
  obtain ⟨h,d,a⟩ := ServicePlatformExitEvidence.incoming_at i sp vec cs cur root other md ok v
  obtain ⟨inc,stop,answer,hits⟩ := ServicePlatformExitWarm.warm_at i h d a md
  refine ⟨inc,?_,?_,?_,stop,answer,hits⟩
  · rw [inc.sp,(view_at i x).1]; exact vec
  · rw [inc.sp,(view_at i x).1]; exact ip
  · rw [BootTraceSample.Metadata,(view_at i x).1]; exact md

private theorem fields (i : Bool) (k : XSt) (t : BootInterrupt.Trap) :
    let y := BootInterrupt.install k i t
    y.m.mem (BootInterrupt.frame i + 120) = t.vector ∧ y.m.mem (BootInterrupt.frame i + 136) = t.ip ∧
      y.m.mem (BootInterrupt.frame i + 144) = 0x23 := by
  intro y
  have past : BootInterrupt.current < BootInterrupt.frame i := by cases i <;> decide
  have ne (n : Nat) : BootInterrupt.frame i + n ≠ BootInterrupt.current := by omega
  simp [y,BootInterrupt.install,ne,Nat.add_assoc]

theorem sample_at (i : Bool) (l : Live ram u s m i) (n : Normal u s m gf e i) :
    Sample (irqAt i (e.kernel s)) i := by
  have low (a : Nat) (b : a+8 ≤ BootInterrupt.frame i + 120) : (e.kernel s).m.mem a = word m a :=
    ServicePlatformYieldState.agree fun j _ _ => off_at i l n j (.inl (by omega))
  have sp : (e.kernel s).r RSP = BootInterrupt.frame i + 120 := (congrFun n.regs RSP).trans rfl
  have md : BootTraceSample.Metadata (e.kernel s) i staged := by
    unfold BootTraceSample.Metadata
    rw [low _ (by cases i <;> decide),low _ (by cases i <;> decide)]; exact l.metadata
  obtain ⟨vec,ip,cs⟩ := fields i (ServicePlatformFirstData.replace s m)
    (BootGate.trap .exit (user u s 0x200044) gf)
  exact lifted i sp ((n.aligned _ (by cases i <;> decide)).trans vec)
    ((n.aligned _ (by cases i <;> decide)).trans ip) ((n.aligned _ (by cases i <;> decide)).trans cs)
    ((low _ (by cases i <;> decide)).trans l.current) ((low _ (by cases i <;> decide)).trans l.record)
    ((low _ (by cases i <;> decide)).trans l.peer) md ((low _ (by cases i <;> decide)).trans l.ok)
    ((low _ (by cases i <;> decide)).trans l.value)

theorem sample (l : Live ram u s m) (n : Normal u s m gf e) : Sample (irq (e.kernel s)) :=
  sample_at false l n

#print axioms invoke_at
#print axioms off_at
#print axioms view_at
#print axioms sample_at
#print axioms invoke
#print axioms sample
end FormLang.Architecture.ServicePlatformExitSample
