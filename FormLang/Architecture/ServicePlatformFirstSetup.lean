import FormLang.Architecture.ServicePlatformFirstEffect
import FormLang.Architecture.ServicePlatformFirstWalk

/-! Execute the pinned selector and setup against the live root and actual
byte memory. The chosen incoming low walk may be either tenant. The window
after MOV CR3 must use A. -/
namespace FormLang.Architecture.ServicePlatformFirstSetup
open Backend.X64 BootByteWalk ServicePlatformFirstResume ServicePlatformFirstSwitch
open ServicePlatformFirstSplit ServicePlatformFirstEffect ServicePlatformFirstWalk
open Sys.KBootPages (Tenant)

variable {ram m initial : Bytes}

def selected (x : XSt) := switch (select x 0x109000) 0x103000
def prepared (x : XSt) := lower (stack (selected x) 16384) 176

private theorem loaded (x : XSt) (n : Bytes) : underA (selected x) n = some (selected x,n) := by
  have root : (selected x).m.cr3 = Sys.KBootPages.root .a * 4096 := by
    simp [selected,switch,XSt.set,X86.step,X86.upd,Sys.KBootPages.root]
  simp [underA,root]

private theorem enter (t : Tenant) (x : XSt) {n o : Bytes}
    (gate : pull t 0x10011b 10 m PairedImage.firstJob = some (PairedImage.firstJob,n))
    (block : pull t 0x100337 15 n before = some (before,o))
    (root : word (ServicePlatformFirstWrites.put o 0x101128 0x109000) 0x109008 = 0x103000) :
    beginJob t x m = some (selected x, ServicePlatformFirstWrites.put o 0x101128 0x109000) := by
  obtain ⟨job, jump, current, disp, _⟩ := operands
  have reg : (select x 0x109000).r 0 = 0x109000 := rfl
  simp only [beginJob, gate, Option.bind_eq_bind, Option.bind_some, job, jump, block, current, disp,
    reg, Nat.reduceAdd, root]
  exact loaded x _

theorem begin_job (h : ServicePlatform.Handoff initial ram) (l : Live ram m)
    (t : Tenant) (x : XSt) :
    beginJob t x m = some (selected x, published t m) ∧ Live ram (published t m) := by
  obtain ⟨gate, a⟩ := l.pull t (by decide) (by decide) l.code.gate
  obtain ⟨block, b⟩ := a.pull t (by decide) (by decide) (blocks a.code).1
  have stored : Live ram (published t m) := b.write _ _ (by decide) (by decide)
  exact ⟨enter t x gate block (stored.root h), stored⟩

theorem arm_job (l : Live ram m) (x : XSt) :
    arm (selected x) m = some (prepared x,armed m) ∧ Live ram (armed m) := by
  obtain ⟨block, a⟩ := l.pull .a (by decide) (by decide) (blocks l.code).2
  refine ⟨?_,a.write _ _ (by decide) (by decide)⟩
  obtain ⟨_, _, _, _, add, tss, sub⟩ := operands
  have sp : (prepared x).r RSP = BootInterrupt.frame false := (switched x).sp
  have top : (stack (selected x) 16384).r RSP = 0x10d000 := by
    simp [selected,stack,switch,select,XSt.r,XSt.set,X86.step,X86.upd,RSP]
  simp only [arm, block, Option.bind_eq_bind, Option.bind_some, add, tss, sub, top,
    ← armed.eq_def, ← prepared.eq_def, sp, beq_self_eq_true, guard, ↓reduceIte, pure]

theorem fetch (h : ServicePlatform.Handoff initial ram) (l : Live ram m)
    (t : Tenant) (x : XSt) :
    beginJob t x m = some (selected x,published t m) ∧
    arm (selected x) (published t m) = some (prepared x,armed (published t m)) ∧
    pull .a 0x10035c 39 (armed (published t m)) PairedImage.restoreBytes =
      some (PairedImage.restoreBytes, finalRam t m) ∧
    Switched x (prepared x) ∧ Live ram (finalRam t m) := by
  obtain ⟨job,a⟩ := begin_job h l t x
  obtain ⟨stack,b⟩ := arm_job a x
  obtain ⟨code,c⟩ := b.pull .a (by decide) (by decide) b.code.restore
  exact ⟨job, stack, code, switched x, c⟩

#print axioms begin_job
#print axioms arm_job
#print axioms fetch
end FormLang.Architecture.ServicePlatformFirstSetup
