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
open BootWrapped (stack)
open BootPair (token)
open BootInterrupt (frame)

/-- Execute both sides of the same CALL. -/
def runAt (i : Bool) (o : Output) (e : Event) : Option XSt := do
  let c ← ServicePlatformYieldRun.runAt i o e
  ServicePlatformYieldStep.run c.args

def run := runAt false

structure Dispatched (o : Output) (e : Event) (w : XSt) (i : Bool := false) : Prop where
  executed : runAt i o e = some w
  path : ∃ c z, Called o e c i ∧ XSteps Dispatch.program 0 (issue service c.args) 24 z 22 ∧
    z.m.mem (z.r RSP) = 0x100326 ∧ nextPC service z = 0x100337 ∧ w = reload service z
  selected : w.r 0 = token (!i)
  sp : w.r RSP = frame i
  image : Image o e w i
  aligned : ∀ a, a%8 = 0 → word (byte w) a = w.m.mem a
  untouched : ∀ a, ServicePlatformYieldPaid.OutsideAt i a → byte w a = e.ram a

variable {i : Bool} {o : Output} {e : Event} {c : Issued} {z w : XSt}

private theorem layout (s : ServicePlatformYieldState.State o e i) (h : Called o e c i)
    (path : XSteps Dispatch.program 0 (issue service c.args) 24 z 22)
    (ret : (reload service z).r 0 = token (!i))
    (slot : (reload service z).m.mem (token i) = token i)
    (mem : ∀ a, (a < stack i - 48 ∨ frame i ≤ a) → a ≠ token i → a ≠ 0x101130 →
      (reload service z).m.mem a = c.args.m.mem a) :
    (reload service z).r RSP = frame i ∧ Image o e (reload service z) i := by
  obtain ⟨sp,ra,spill⟩ := ServicePlatformYieldSpill.spills_at i h.ready path
  have bounds : token i < frame i ∧ 0x101130 < frame i := by cases i <;> decide
  refine ⟨sp,slot,ServicePlatformYieldStep.result_at i h.ready path ret,ra,?_,?_,?_⟩
  · intro i hi
    exact (spill i hi).trans (congrArg (fun x : XSt => x.r regs[i]) h.projected)
  · intro k hk
    have length : BootInterrupt.regs.length = 15 := rfl
    rw [mem _ (by omega) (by omega) (by omega),h.saved]
    exact ServicePlatformYieldTrace.registers_at s.input _ k hk
  · intro a al sep ne other
    rw [mem a (by omega) ne other,h.saved]
    have align : stack i % 8 = 0 := by cases i <;> decide
    exact ServicePlatformYieldTrace.outside_at i _ _ _ (by omega)

/-- Every modified word can be reconstructed, not just the result slot.
Elsewhere the original byte view already witnesses round-trip equality. -/
private theorem aligned (s : ServicePlatformYieldState.State o e i) (h : Called o e c i)
    (r : Image o e w i) (a : Nat) (al : a%8 = 0) : word (byte w) a = w.m.mem a := by
  by_cases untouched : (a < stack i - 48 ∨ frame i + 120 ≤ a) ∧ a ≠ token i ∧ a ≠ 0x101130
  · have eq := r.unchanged a al untouched.1 untouched.2.1 untouched.2.2
    exact (ServicePlatformInitBytes.word_eq al eq).trans eq.symm
  apply ServicePlatformYieldStore.read al
  by_cases slot : a = token i
  · rw [slot,r.slot]; cases i <;> decide
  by_cases result : a = 0x101130
  · rw [result,r.result]; cases i <;> decide
  rcases ServicePlatformYieldImage.stack_cases_at i al (by omega) (by omega) with
    ⟨j,hj,eq⟩ | eq | ⟨k,hk,eq⟩
  · rw [eq,r.spills j hj, ← h.projected]
    exact ServicePlatformYieldWidths.fits_at s h j hj
  · rw [eq,r.ra]; decide
  · rw [eq,r.pushed k hk]
    have mem := List.getElem_mem hk
    have ne : BootInterrupt.regs[k] ≠ RSP := fun bad =>
      (show RSP ∉ BootInterrupt.regs by decide) (bad ▸ mem)
    change X86.upd e.trap.gpr RSP _ BootInterrupt.regs[k] < _
    rw [X86.upd, ite_eq_right ne]
    exact s.input.fits _ mem

theorem dispatch_at (s : ServicePlatformYieldState.State o e i) : ∃ w, Dispatched o e w i := by
  obtain ⟨c,h⟩ := ServicePlatformYieldCall.enter_at s
  obtain ⟨z,path,ra,ret,pc,slot,mem⟩ := ServicePlatformYieldNative.execute_at i staged_paired h.ready h.peer
  obtain ⟨sp,r⟩ := layout s h path ret slot mem
  refine ⟨reload service z,?_,⟨c,z,h,path,ra,pc,rfl⟩,ret,sp,r,aligned s h r,?_⟩
  · simp only [runAt,h.run,Option.bind_eq_bind,Option.bind_some,ServicePlatformYieldStep.replay path ra pc]
  · intro a ha
    exact ServicePlatformYieldStore.off_at i r.unchanged a ha.1 ha.2.1 ha.2.2

theorem Dispatched.fields_at (r : Dispatched o e w i) (j : Nat) (_ : j < 7) :
    w.m.mem (frame i + 120 + 8*j) = (e.kernel o.cpu).m.mem (frame i + 120 + 8*j) := by
  have bounds : token i < frame i ∧ 0x101130 < frame i ∧ frame i % 8 = 0 := by cases i <;> decide
  exact r.image.unchanged _ (by omega) (by omega) (by omega) (by omega)

theorem dispatch (s : ServicePlatformYieldState.State o e) : ∃ w, Dispatched o e w :=
  dispatch_at s

theorem Dispatched.outside (r : Dispatched o e w) :
    ∀ a, ServicePlatformYieldPaid.Outside a → byte w a = e.ram a := r.untouched

theorem Dispatched.fields (r : Dispatched o e w) (j : Nat) (hj : j < 7) :
    w.m.mem (0x10cfc8+8*j) = (e.kernel o.cpu).m.mem (0x10cfc8+8*j) := r.fields_at j hj

#print axioms dispatch_at

end FormLang.Architecture.ServicePlatformYieldDispatch
