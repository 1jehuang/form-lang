import FormLang.Architecture.ServicePlatformPeerLive
import FormLang.Architecture.ServicePlatformPeerResume
import FormLang.Architecture.ServicePlatformPeerEffect
import FormLang.Architecture.ServicePlatformPeerSwitch
import FormLang.Architecture.ServicePlatformPeerIncoming

/-! The first window follows the branch from TEST, not the initial job gate.
Publishing B and moving its root into CR3 changes the table for the very next
read. No assumption that B's supervisor walk has already been accessed. -/
namespace FormLang.Architecture.ServicePlatformPeerSetup
open Backend.X64 BootByteWalk ServicePlatformFirstSplit
open ServicePlatformPeerEffect ServicePlatformPeerLive ServicePlatformPeerResume
open ServicePlatformPeerSwitch
open ServicePlatformFirstResume (pull Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)

variable {initial ram m : Bytes} {w : XSt} {o : Output} {e : Event}

private theorem begin_job (h : ServicePlatform.Handoff initial ram) (l : Live ram m)
    (rootA : w.m.cr3 = 0x103000) (job : w.r 0 = 0x113000) :
    beginJob w m = some (selected w,published m) ∧ Live ram (published m) := by
  obtain ⟨code,n⟩ := l.pull .a (by decide) (by decide) (blocks l.code).1
  have pub : Live ram (published m) := n.write _ _ (by decide) (by decide)
  obtain ⟨_,_,current,disp,_⟩ := operands
  refine ⟨?_,pub⟩
  simp only [beginJob,ServicePlatformYieldRead.exact_block,rootA,job,code,current,disp,
    Nat.reduceAdd,← published.eq_def,pub.kept.root h,← selected.eq_def,root,
    beq_self_eq_true,Bool.and_self,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some]

private theorem at_arm {x y : XSt} {n : Bytes} {code : ByteArray}
    (read : ServicePlatformYieldRead.block .b 0x100346 22 m after = some (code,n))
    (add : Sys.KBootPages.le code 3 4 = 16384) (tss : Sys.KBootPages.le code 11 4 = 0x1010c4)
    (sub : Sys.KBootPages.le code 18 4 = 176)
    (raised : (ServicePlatformFirstSwitch.stack x 16384).r RSP = 0x117000)
    (lowered : ServicePlatformFirstSwitch.lower (ServicePlatformFirstSwitch.stack x 16384) 176 = y)
    (sp : y.r RSP = BootInterrupt.frame true) :
    arm x m = some (y,ServicePlatformFirstWrites.put n 0x1010c4 0x117000) := by
  simp only [arm,read,add,tss,sub,raised,lowered,sp,beq_self_eq_true,guard,↓reduceIte,pure,
    Option.bind_eq_bind,Option.bind_some]

private theorem arm_job (l : Live ram m) (job : w.r 0 = 0x113000) :
    arm (selected w) m = some (prepared w,armed m) ∧ Live ram (armed m) := by
  obtain ⟨code,n⟩ := l.pull .b (by decide) (by decide) (blocks l.code).2
  refine ⟨?_,n.write 0x1010c4 0x117000 (by decide) (by decide)⟩
  obtain ⟨_,_,_,_,add,tss,sub⟩ := operands
  exact at_arm ((ServicePlatformYieldRead.exact_block _ _ _ _ _).trans code) add tss sub
    (top job) rfl (switched job).sp

structure Setup (ram : Bytes) (w : XSt) : Prop where
  rootA : w.m.cr3 = 0x103000
  start : beginJob w (byte w) = some (selected w,published (byte w))
  stack : arm (selected w) (published (byte w)) = some (prepared w,armed (published (byte w)))
  code : pull .b 0x10035c 39 (armed (published (byte w))) PairedImage.restoreBytes =
    some (PairedImage.restoreBytes,finalRam (byte w))
  switched : Switched w (prepared w)
  live : Live ram (finalRam (byte w))

theorem setup (h : ServicePlatform.Handoff initial ram) (l : Live ram (byte w))
    (d : ServicePlatformYieldDispatch.Dispatched o e w) : Setup ram w := by
  have rootA := ServicePlatformPeerIncoming.root d
  obtain ⟨job,n⟩ := begin_job h l rootA d.selected
  obtain ⟨ready,r⟩ := arm_job n d.selected
  obtain ⟨code,post⟩ := r.pull .b (by decide) (by decide) r.code.restore
  exact ⟨rootA,job,ready,code,switched d.selected,post⟩

#print axioms setup
end FormLang.Architecture.ServicePlatformPeerSetup
