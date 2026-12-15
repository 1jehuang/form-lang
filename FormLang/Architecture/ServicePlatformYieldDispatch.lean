import FormLang.Architecture.ServicePlatformYieldWidths
import FormLang.Architecture.ServicePlatformYieldImage
import FormLang.Architecture.ServicePlatformYieldPaid

/-! The peer arm of form_dispatch in the warmed dispatcher ABI, including
its six spills and the caller's RET, reload and TEST. No translation hit is
inferred from an instruction walk. Only aligned words are compared to byte
RAM. In particular, byte agreement is not whole-machine equality. -/
namespace FormLang.Architecture.ServicePlatformYieldDispatch
open Backend.X64 Backend.X64ShippedPaired BootCallSite
open BootByteWalk (Bytes word)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldRun (Issued)
open ServicePlatformYieldCall (Called)
open ServicePlatformYieldImage (Image)
open ServicePlatformYieldSpill (regs)
open ServicePlatformInitBytes (byte)

/-- Execute both sides of the same CALL. -/
def run (o : Output) (e : Event) : Option XSt := do
  let c ← ServicePlatformYieldRun.run o e
  ServicePlatformYieldStep.run c.args

structure Dispatched (o : Output) (e : Event) (w : XSt) : Prop where
  executed : run o e = some w
  path : ∃ c z, Called o e c ∧ XSteps Dispatch.program 0 (issue service c.args) 24 z 22 ∧
    z.m.mem (z.r RSP) = 0x100326 ∧ nextPC service z = 0x100337 ∧ w = reload service z
  selected : w.r 0 = 0x113000
  sp : w.r RSP = 0x10cf50
  image : Image o e w
  aligned : ∀ a, a%8 = 0 → word (byte w) a = w.m.mem a
  outside : ∀ a, ServicePlatformYieldPaid.Outside a → byte w a = e.ram a

variable {o : Output} {e : Event} {c : Issued} {z w : XSt}

private theorem layout (s : ServicePlatformYieldState.State o e) (h : Called o e c)
    (path : XSteps Dispatch.program 0 (issue service c.args) 24 z 22)
    (ret : (reload service z).r 0 = 0x113000)
    (slot : (reload service z).m.mem 0x109000 = 0x109000)
    (mem : ∀ a, (a < 0x10cf18 ∨ 0x10cf50 ≤ a) → a ≠ 0x109000 → a ≠ 0x101130 →
      (reload service z).m.mem a = c.args.m.mem a) :
    (reload service z).r RSP = 0x10cf50 ∧ Image o e (reload service z) := by
  obtain ⟨sp,ra,spill⟩ := ServicePlatformYieldSpill.spills h.ready path
  refine ⟨sp,slot,ServicePlatformYieldStep.result h.ready path ret,ra,?_,?_,?_⟩
  · intro i hi
    exact (spill i hi).trans (congrArg (fun x : XSt => x.r regs[i]) h.projected)
  · intro k hk
    have length : BootInterrupt.regs.length = 15 := rfl
    rw [mem _ (by omega) (by omega) (by omega),h.saved]
    exact ServicePlatformYieldTrace.registers s.input _ k hk
  · intro a al sep ne other
    rw [mem a (by omega) ne other,h.saved]
    exact ServicePlatformYieldTrace.outside _ _ _ (by omega)

/-- Every modified word can be reconstructed, not just the result slot.
Elsewhere the original byte view already witnesses round-trip equality. -/
private theorem aligned (s : ServicePlatformYieldState.State o e) (h : Called o e c)
    (r : Image o e w) (a : Nat) (al : a%8 = 0) : word (byte w) a = w.m.mem a := by
  by_cases untouched : (a < 0x10cf18 ∨ 0x10cfc8 ≤ a) ∧ a ≠ 0x109000 ∧ a ≠ 0x101130
  · have eq := r.unchanged a al untouched.1 untouched.2.1 untouched.2.2
    exact (ServicePlatformInitBytes.word_eq al eq).trans eq.symm
  apply ServicePlatformYieldStore.read al
  by_cases slot : a = 0x109000
  · rw [slot,r.slot]; decide
  by_cases result : a = 0x101130
  · rw [result,r.result]; decide
  rcases ServicePlatformYieldImage.stack_cases al (by omega) (by omega) with
    ⟨i,hi,rfl⟩ | rfl | ⟨k,hk,rfl⟩
  · rw [r.spills i hi, ← h.projected]
    exact ServicePlatformYieldWidths.fits s h i hi
  · rw [r.ra]; decide
  · rw [r.pushed k hk]
    have mem := List.getElem_mem hk
    have ne : BootInterrupt.regs[k] ≠ RSP := fun bad =>
      (show RSP ∉ BootInterrupt.regs by decide) (bad ▸ mem)
    change X86.upd e.trap.gpr RSP _ BootInterrupt.regs[k] < _
    rw [X86.upd, ite_eq_right ne]
    exact s.input.fits _ mem

theorem dispatch (s : ServicePlatformYieldState.State o e) : ∃ w, Dispatched o e w := by
  obtain ⟨c,h⟩ := ServicePlatformYieldCall.enter s
  obtain ⟨z,path,ra,ret,pc,slot,mem⟩ := ServicePlatformYieldNative.execute staged_paired h.ready h.peer
  obtain ⟨sp,r⟩ := layout s h path ret slot mem
  refine ⟨reload service z,?_,⟨c,z,h,path,ra,pc,rfl⟩,ret,sp,r,aligned s h r,?_⟩
  · simp only [run,h.run,Option.bind_eq_bind,Option.bind_some,ServicePlatformYieldStep.replay path ra pc]
  · intro a ha
    exact ServicePlatformYieldStore.off r.unchanged a ha.1 ha.2.1 ha.2.2

theorem Dispatched.fields (r : Dispatched o e w) (j : Nat) (_ : j < 7) :
    w.m.mem (0x10cfc8+8*j) = (e.kernel o.cpu).m.mem (0x10cfc8+8*j) :=
  r.image.unchanged _ (by omega) (by omega) (by omega) (by omega)

end FormLang.Architecture.ServicePlatformYieldDispatch
