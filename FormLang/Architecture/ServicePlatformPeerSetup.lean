import FormLang.Architecture.ServicePlatformPeerLive
import FormLang.Architecture.ServicePlatformPeerResume
import FormLang.Architecture.ServicePlatformPeerEffect
import FormLang.Architecture.ServicePlatformPeerSwitch
import FormLang.Architecture.ServicePlatformPeerIncoming

/-! The first window follows TEST. Publishing the selected record and moving
its root into CR3 changes the table for the very next read. Neither direction
requires the destination supervisor walk to be marked on entry. -/
namespace FormLang.Architecture.ServicePlatformPeerSetup
open Backend.X64 BootByteWalk ServicePlatformFirstSplit
open ServicePlatformPeerEffect ServicePlatformPeerLive ServicePlatformPeerResume
open ServicePlatformPeerSwitch
open ServicePlatformFirstResume (pull Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open BootPair (token)
open ServiceHandoff (jobId)

variable {initial ram m : Bytes} {w : XSt} {o : Output} {e : Event} {i : Bool}

/-- Publishing the current token does not change the selected root word. -/
private theorem recorded (i : Bool) (m : Bytes) :
    word (publishedAt i m) (token i + 8) = word m (token i + 8) := by
  apply ServicePlatformYieldState.agree
  intro a lo hi
  have bounds : (0x109008 ≤ a ∧ a < 0x109010) ∨ (0x113008 ≤ a ∧ a < 0x113010) := by
    cases i
    · exact .inl ⟨lo,hi⟩
    · exact .inr ⟨lo,hi⟩
  rw [publishedAt,ServicePlatformFirstWrites.off _ _ _ _ (by omega)]
  let b := Sys.KBootPages.root (jobId (!i)) * 4096
  have root : b = 0x103000 ∨ b = 0x10d000 := by unfold b; cases i <;> decide
  change access (access (access m b) (b+4096)) (b+8192) a = m a
  simp only [access,mark,ite_eq_right (show a ≠ b+8192 by omega),
    ite_eq_right (show a ≠ b+4096 by omega),ite_eq_right (show a ≠ b by omega)]

private theorem begin_job (l : Live ram m)
    (old : w.m.cr3 = Sys.KBootPages.root (jobId (!i)) * 4096) (job : w.r 0 = token i)
    (load : word m (token i + 8) = Sys.KBootPages.root (jobId i) * 4096) :
    beginJobAt i w m = some (selectedAt i w,publishedAt i m) ∧ Live ram (publishedAt i m) := by
  obtain ⟨code,n⟩ := l.pull (jobId (!i)) (by decide) (by decide) (blocks l.code).1
  obtain ⟨_,_,current,disp,_⟩ := operands
  refine ⟨?_,n.write _ _ (by decide) (by decide)⟩
  simp only [beginJobAt,ServicePlatformYieldRead.exact_block,old,job,code,current,disp,
    ← publishedAt.eq_def,recorded,load,← selectedAt.eq_def,root_at,
    beq_self_eq_true,Bool.and_self,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]

private theorem at_arm {x y : XSt} {n : Bytes} {code : ByteArray}
    (read : ServicePlatformYieldRead.block (jobId i) 0x100346 22 m after = some (code,n))
    (add : Sys.KBootPages.le code 3 4 = 16384) (tss : Sys.KBootPages.le code 11 4 = 0x1010c4)
    (sub : Sys.KBootPages.le code 18 4 = 176)
    (raised : (ServicePlatformFirstSwitch.stack x 16384).r RSP = token i + 16384)
    (lowered : ServicePlatformFirstSwitch.lower (ServicePlatformFirstSwitch.stack x 16384) 176 = y)
    (sp : y.r RSP = BootInterrupt.frame i) :
    armAt i x m = some (y,ServicePlatformFirstWrites.put n 0x1010c4 (token i + 16384)) := by
  simp only [armAt,read,add,tss,sub,raised,lowered,sp,beq_self_eq_true,guard,↓reduceIte,pure,
    Option.bind_eq_bind,Option.bind_some]

private theorem arm_job (l : Live ram m) (job : w.r 0 = token i) :
    armAt i (selectedAt i w) m = some (preparedAt i w,armedAt i m) ∧ Live ram (armedAt i m) := by
  obtain ⟨code,n⟩ := l.pull (jobId i) (by decide) (by decide) (blocks l.code).2
  refine ⟨?_,n.write _ _ (by decide) (by decide)⟩
  obtain ⟨_,_,_,_,add,tss,sub⟩ := operands
  exact at_arm ((ServicePlatformYieldRead.exact_block _ _ _ _ _).trans code) add tss sub
    (top_at i job) rfl (switched_at i job).sp

structure Setup (ram : Bytes) (w : XSt) (i : Bool := true) : Prop where
  incoming : w.m.cr3 = Sys.KBootPages.root (jobId (!i)) * 4096
  start : beginJobAt i w (byte w) = some (selectedAt i w,publishedAt i (byte w))
  stack : armAt i (selectedAt i w) (publishedAt i (byte w)) =
    some (preparedAt i w,armedAt i (publishedAt i (byte w)))
  code : pull (jobId i) 0x10035c 39 (armedAt i (publishedAt i (byte w))) PairedImage.restoreBytes =
    some (PairedImage.restoreBytes,finalRamAt i (byte w))
  switched : Switched w (preparedAt i w) i
  live : Live ram (finalRamAt i (byte w))

theorem Setup.rootA (a : Setup ram w) : w.m.cr3 = 0x103000 := a.incoming

theorem selected (i : Bool) (l : Live ram (byte w))
    (load : word (byte w) (token i + 8) = Sys.KBootPages.root (jobId i) * 4096)
    (old : w.m.cr3 = Sys.KBootPages.root (jobId (!i)) * 4096)
    (job : w.r 0 = token i) : Setup ram w i := by
  obtain ⟨call,n⟩ := begin_job l old job load
  obtain ⟨ready,r⟩ := arm_job n job
  obtain ⟨code,post⟩ := r.pull (jobId i) (by decide) (by decide) r.code.restore
  exact ⟨old,call,ready,code,switched_at i job,post⟩

theorem setup_at (i : Bool) (l : Live ram (byte w))
    (load : word (byte w) (token i + 8) = Sys.KBootPages.root (jobId i) * 4096)
    (d : ServicePlatformYieldDispatch.Dispatched o e w (!i)) : Setup ram w i := by
  have old := ServicePlatformPeerIncoming.root_at (!i) d
  have job : w.r 0 = token i := by simpa only [Bool.not_not] using d.selected
  exact selected i l load old job

theorem setup (h : ServicePlatform.Handoff initial ram) (l : Live ram (byte w))
    (d : ServicePlatformYieldDispatch.Dispatched o e w) : Setup ram w :=
  setup_at true l (l.kept.root h) d

#print axioms selected
#print axioms setup_at
#print axioms setup
end FormLang.Architecture.ServicePlatformPeerSetup
