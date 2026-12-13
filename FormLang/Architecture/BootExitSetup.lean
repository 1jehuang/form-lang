import FormLang.Architecture.BootExitToReset
import FormLang.Architecture.BootExitContext

/-! Discharge of `BootExitToReset.complete` premises from the admitted image.

`BootExitToReset.complete` takes an incoming IRQ state, a vector-129 word, a
receipt certificate, loaded metadata, a canonical sampled exit and two
writable data-page hits. Here all but the page hits come from
`ServiceCapstone.check` and `Exit.check` via `BootExitContext`. The page hits
are a fact about the supervisor TLB view only. The committed
`BootExitContext.kernel` view caches just the job records, result and stacks,
so they are stated for an arbitrary supervisor view `K` that agrees with it on
CR3 (`reaches_reset`). For the explicit identity-cached view `warm` they are
proved too (`reaches_reset_warm`, no machine premises left).

Remaining premises: `SetupBytes` for the linkage half (`sites_of_check`): the
bytes at 0x150b are covered by neither `PairedImage.blocks` nor
`Receipt.spans`. The returning serial computation is not a hypothesis of
`complete`: it is erased by the stack projection of `BootExitToReset` and
stays a modeling assumption of that file. -/
namespace FormLang.Architecture.BootExitSetup
open Backend.X64 Guest BootPair BootInterrupt ServiceHandoff ServiceCertificate ServiceExitGate
open BootExitToReset BootSerialAccess BootWrapped
open BootTSS (tenant)

/-- Linkage from the checked service image, only `SetupBytes` remains. -/
theorem sites_of_check {b uart} (ok : ServiceCapstone.check b = some uart)
    (s : SetupBytes b) :
    Linked b ∧ decode 0x1223 service.pc (span b 0x1223 237) = some service ∧
    service.target = 0xff000 + 0x150b ∧ decode 0x150b reset.pc (span b 0x150b 22) = some reset ∧
    b.extract (reset.target - 0xff000) (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩ := by
  obtain ⟨p,r⟩ := gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  exact BootExitToReset.sites p r s

private theorem installed {s : XSt} {i : Bool} {t : Trap} (vec : t.vector = 129)
    (md : BootTraceSample.Metadata s i b') :
    (install s i t).m.mem ((install s i t).r RSP) = 129 ∧
    BootTraceSample.Metadata (install s i t) i b' := by
  have keep (a) (below : a < frame i) (ne : a ≠ current) :
      (install s i t).m.mem a = s.m.mem a := by
    simp only [install,ite_eq_right ne]
    repeat' split
    all_goals first | rfl | omega
  have small : current < token i ∧ token i + 32 < frame i := by cases i <;> decide
  refine ⟨?_,?_⟩
  · have ne : frame i + 120 ≠ current := by omega
    change (install s i t).m.mem (frame i+120) = _
    simp [install,ne,vec]
  · unfold BootTraceSample.Metadata
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact md

private theorem sup_mem (K v : XSt) : (supervisor K v).m.mem = v.m.mem := rfl
private theorem sup_cr3 (K v : XSt) : (supervisor K v).m.cr3 = K.m.cr3 := rfl

/-- From the checked image to the first instruction of form_reset, for any
supervisor TLB view `K` with the admitted CR3 that hits the stack, job records,
result page and the two data pages. -/
theorem reaches_reset {b uart} (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (i : Bool) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat)
    (K : XSt) (ctx : Context K i) (cr3 : K.m.cr3 = (BootExitContext.kernel b i).m.cr3)
    (data : DataHits K i) :
    ∃ y z n irq, Shim.Run (Shim.region b) 0x200002 (BootExitContext.user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      BootIDT.invoke b 129 true (supervisor K (Exit.publish (exec1 .ret z))) i
        (BootTSS.setStack (BootTSS.planned b i) u) gf = some irq ∧
      Incoming irq i ∧ irq.m.mem (irq.r RSP) = 129 ∧
      Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid ∧
      Ready i irq (entry irq) ∧ Scrub.Low.Call (tenant i) (entry irq) := by
  have valid := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  obtain ⟨cert,receipt⟩ := gate valid
  obtain ⟨y,z,n,stage,path,bound,c0⟩ := BootExitContext.complete ok exit i
  let v := Exit.publish (exec1 .ret z)
  let s := supervisor K v
  have c : ContextAt b i s := by
    have root := c0.root
    have other := c0.other
    have md := c0.metadata
    unfold BootTraceSample.Metadata at md
    rw [sup_mem,sup_cr3] at root
    rw [sup_mem] at other md
    refine ⟨⟨ctx.stackPage,ctx.jobs,ctx.resultPage⟩,?_,?_,?_⟩
    · rw [sup_mem,sup_cr3,root,cr3]
    · rw [sup_mem]; exact other
    · unfold BootTraceSample.Metadata; rw [sup_mem]; exact md
  obtain ⟨r,irq,sel,hit,incoming,_,sample⟩ :=
    ServiceExitGate.delivered ok exit (BootExitContext.start b i) stage path K u cs gf c
  have sel' := BootTSS.selected cert i
  rw [sel'] at sel; cases sel
  let user := BootTSS.setStack (BootTSS.planned b i) u
  let t := BootGate.trap .exit user gf
  have run := BootIDT.delivers cert .exit s i user gf
  rw [BootGate.run_correct cert (show user.cs = 0x23 from cs)
    (BootTSS.stack cert sel' u).1] at run
  have eq : irq = install s i t := by
    have := hit.symm.trans run; cases this; rfl
  subst eq
  obtain ⟨vec,md⟩ := installed (t := t) rfl c.metadata
  have data' : DataHits (install s i t) i := data
  obtain ⟨route,ready,call⟩ :=
    BootExitToReset.complete incoming vec receipt md data' (sample outer.ra)
  exact ⟨y,z,n,install s i t,stage,path,bound,run,incoming,vec,route,ready,call⟩

/-- Supervisor identity leaf for every low page: present, writable, dirty,
supervisor only, protection key zero. -/
def leaf (v : Nat) : Nat := v*4096 + 67

/-- The committed kernel view with identity leaves cached for all low pages. -/
def cached (x : XSt) : XSt := {x with m := {x.m with tlb := fun _ v => some (leaf v)}}

theorem cached_cr3 (x : XSt) : (cached x).m.cr3 = x.m.cr3 := rfl

def warm (b : Image) (i : Bool) : XSt := cached (BootExitContext.kernel b i)

theorem warm_hit (b : Image) (i : Bool) {a : Nat} (lo : a < X86.KBASE) (w : Bool) :
    Dispatch.Low.Hit (warm b i).m a w := by
  have small : X86.vpn a < 2^40 := by unfold X86.vpn X86.KBASE at *; simp at lo; omega
  refine ⟨lo,leaf (X86.vpn a),rfl,?_,?_,?_⟩
  · unfold leaf X86.dBit; cases w <;> simp <;> omega
  · unfold leaf X86.allowed X86.wBit X86.uBit
    have : (warm b i).m.cpl = 0 := rfl
    cases w <;> simp [this] <;> omega
  · unfold leaf X86.fr X86.nextBase X86.vpn at *
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem warm_context (b : Image) (i : Bool) : Context (warm b i) i ∧ DataHits (warm b i) i := by
  have l : ∀ j : Bool, stack j < X86.KBASE ∧ 8*slot j < X86.KBASE ∧ 8*result < X86.KBASE ∧
      BootTraceSample.physical j + 4096 < X86.KBASE := by decide
  refine ⟨⟨fun w => warm_hit b i (l i).1 w,fun j w => warm_hit b i (l j).2.1 w,
    fun w => warm_hit b i (l i).2.2.1 w⟩,fun n hn => warm_hit b i ?_ true⟩
  have := (l i).2.2.2; omega

/-- No machine-state premises: only the checked image, `Exit.check`
and the trap inputs. -/
theorem reaches_reset_warm {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (i : Bool) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) :
    ∃ y z n irq, Shim.Run (Shim.region b) 0x200002 (BootExitContext.user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      BootIDT.invoke b 129 true (supervisor (warm b i) (Exit.publish (exec1 .ret z))) i
        (BootTSS.setStack (BootTSS.planned b i) u) gf = some irq ∧
      Incoming irq i ∧ irq.m.mem (irq.r RSP) = 129 ∧
      Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid ∧
      Ready i irq (entry irq) ∧ Scrub.Low.Call (tenant i) (entry irq) :=
  reaches_reset ok exit i u cs gf (warm b i) (warm_context b i).1 (cached_cr3 _) (warm_context b i).2

end FormLang.Architecture.BootExitSetup
