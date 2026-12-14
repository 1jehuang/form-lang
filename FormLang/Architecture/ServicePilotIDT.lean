import FormLang.Architecture.ServicePilotRestore

/-! The pilot relocates the exception vector table, not the three final
interrupt gates. As in BootIDT assume successful installation, valid kernel
segments, no IST, no intervening descriptor writes and successful delivery.
This stops at the shared CLD. Exception stubs and handler are not covered. -/
namespace FormLang.Architecture.ServicePilotIDT
open BootIDT BootGate BootInterrupt Backend.X64
open Sys.KBootPages (le)
open Sys.X86Trap (St deliver)

/-- MOV ESI, vectors at 0x100740 instead of the paired 0x100d14. -/
def setup := (PairedImage.idtSetup.set! 6 0x40).set! 7 0x07

def check (b : ByteArray) :=
  b.extract 0x107d 0x10c9 == setup && b.extract 0x1125 0x113e == PairedImage.gateWriter &&
  b.extract 0x20ae 0x20b8 == PairedImage.idtr && b.extract 0x3208 0x3210 == PairedImage.zeroHigh &&
  b.extract 0x3808 0x3810 == PairedImage.zeroHigh && b.extract 0x3818 0x3820 == PairedImage.zeroHigh &&
  b.extract 0x1223 0x123a == PairedImage.interruptBytes.extract 0 23

def target (b : ByteArray) (v : Nat) (sw : Bool) : Option Nat := do
  guard (check b)
  select (b.extract 0x20ae 0x20b8) (built b (b.extract 0x107d 0x10c9)) v sw

theorem selected {b : ByteArray} (ok : check b) (g : Gate) (sw : Bool) :
    target b (vector g) sw = if sw && !userInt g then none else some (base+offset g) := by
  unfold target
  rw [ok]
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨s,_⟩,idtr⟩,t⟩,y⟩,e⟩,_⟩ := ok
  rw [s,idtr]
  change select PairedImage.idtr (built b setup) (vector g) sw = _
  have desc := desc_of_sites setup (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t y e g
  unfold select
  rw [show le PairedImage.idtr 2 8 = 0x102000 by decide +kernel,desc]
  cases sw <;> cases g <;> decide +kernel

def invoke (b : ByteArray) (v : Nat) (sw : Bool) (s : XSt) (u : St) (gf : Nat → Nat) : Option XSt := do
  let pc ← target b v sw
  let hw := deliver pc gf (prior s false u)
  let (vec,next) ← decode (b.extract 0x1223 0x123a) hw.rip
  guard (next == 0x100239)
  return project s {push vec (push 0 hw) with rip := next}

theorem deny_timer_int {b : ByteArray} (ok : check b) (s : XSt) (u : St) (gf : Nat → Nat) :
    invoke b 32 true s u gf = none := by
  unfold invoke
  rw [show target b 32 true = none from selected ok .timer true]; rfl

theorem normalized {b : ByteArray} (ok : check b) (g : Gate) (s : XSt) (u : St)
    (cs : u.cs = 0x23) (top : 8*u.rsp0 = 0x10d000) (gf : Nat → Nat) :
    invoke b (vector g) (userInt g) s u gf = some (install s false (trap g u gf)) := by
  have stub : decode (b.extract 0x1223 0x123a) (base+offset g) = some (vector g,0x100239) := by
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.2]; cases g <;> decide +kernel
  unfold invoke
  rw [selected ok,ite_eq_right (show ¬ (userInt g && !userInt g) = true by cases g <;> decide)]
  have pc : (deliver (base+offset g) gf (prior s false u)).rip = base+offset g := rfl
  simp only [Option.bind_eq_bind,Option.bind,pc,stub]
  exact congrArg some (BootGate.normalized (i := false) cs top s g gf).2.2.2

open ServicePilotFrame BootTSS

/-- The guest may change its general registers, IP and user stack before
delivery. Only its saved CS is constrained. The supervisor TSS field is
read back from the resume store, not supplied by the intervening guest. -/
theorem handoff {b : ByteArray} (ok : check b) (resume : ServicePilotRestore.accept b)
    (taskOK : ServicePilotRestore.taskCheck b) (x : XSt) (q : Request) (scratch : St)
    (ip : Sys.X86Trap.canonical (entry q)) (mem : Nat → UInt8) :
    ∃ r u, resumeAt b (BootPair.token false) = some r ∧ r.root = 0x103000 ∧
      r.restore = frame false ∧
      BootRestore.execute b (BootRestore.view (build x q) false scratch) = some u ∧
      Initial q u ∧ ∀ (g : Gate) (s : XSt) (v : St), v.cs = u.cs → ∀ gf,
        invoke b (vector g) (userInt g) s (fromBytes (writeStack mem 0x1010c0 r) 0x1010c0 v) gf =
          some (install s false (trap g v gf)) := by
  obtain ⟨r,u,chosen,root,location,run,initial,top⟩ :=
    ServicePilotRestore.handoff resume taskOK x q scratch ip mem
  refine ⟨r,u,chosen,root,location,run,initial,?_⟩
  intro g s v cs gf
  exact normalized ok g s (fromBytes (writeStack mem 0x1010c0 r) 0x1010c0 v)
    (cs.trans initial.cs) top gf

end FormLang.Architecture.ServicePilotIDT
