import FormLang.Architecture.BootExitSetup

/-! Decidable check for `BootExitToReset.SetupBytes`: the 22 bytes at
0x150b (SUB RSP,8 / MOV RDI,[RBX+24] / SHR RDI,3 / MOV ESI,1024 /
CALL rel32) that neither `PairedImage.blocks` nor `Receipt.spans` cover.

No concrete linked boot image is a Lean term in this repository, so the
image half is stated as the premise `setupCheck b = true`, which is a
finite, kernel-decidable test on the bytes. -/
namespace FormLang.Backend.X64SetupCheck
open FormLang.Architecture BootExitToReset BootSerialAccess
open Backend.X64 Guest BootPair BootInterrupt ServiceHandoff ServiceCertificate ServiceExitGate BootWrapped
open BootTSS (tenant)

/-- Expected encoding of the setup span. -/
def expected : List UInt8 :=
  [0x48,0x83,0xec,8,0x48,0x8b,0x7b,24,0x48,0xc1,0xef,3,0xbe,0,4,0,0,0xe8,0x8f,7,0,0]

def setupCheck (b : ByteArray) : Bool := span b 0x150b 22 == expected

theorem setupCheck_iff (b : ByteArray) : setupCheck b = true ↔ SetupBytes b := by
  unfold setupCheck SetupBytes expected; simp

instance (b : ByteArray) : Decidable (SetupBytes b) :=
  decidable_of_iff _ (setupCheck_iff b)

/-- An image that holds `expected` at 0x150b. -/
def witness : ByteArray := ⟨(List.replicate 0x150b (0 : UInt8) ++ expected).toArray⟩

theorem expected_length : expected.length = 22 := rfl

theorem witness_passes : setupCheck witness = true := by decide +kernel

/-- Mutation: the CALL displacement low byte 0x8f changed to 0x90. -/
def mutant : ByteArray :=
  ⟨(List.replicate 0x150b (0 : UInt8) ++ expected.set 18 0x90).toArray⟩

theorem mutant_fails : setupCheck mutant = false := by decide +kernel

theorem mutant_not_setup : ¬ SetupBytes mutant := by
  rw [← setupCheck_iff, mutant_fails]; decide

/-- `BootExitSetup.sites_of_check` with `SetupBytes` replaced by the check. -/
theorem sites_of_checks {b uart} (ok : ServiceCapstone.check b = some uart)
    (s : setupCheck b = true) :
    Linked b ∧ decode 0x1223 service.pc (span b 0x1223 237) = some service ∧
    service.target = 0xff000 + 0x150b ∧ decode 0x150b reset.pc (span b 0x150b 22) = some reset ∧
    b.extract (reset.target - 0xff000) (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩ :=
  BootExitSetup.sites_of_check ok ((setupCheck_iff b).mp s)

/-- `BootExitSetup.reaches_reset_warm` together with the linkage facts, with
`SetupBytes` replaced by `setupCheck`. -/
theorem reaches_reset_warm_checked {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (setup : setupCheck b = true) (i : Bool) (u : Sys.X86Trap.St)
    (cs : u.cs = 0x23) (gf : Nat → Nat) :
    (Linked b ∧ decode 0x150b reset.pc (span b 0x150b 22) = some reset) ∧
    ∃ y z n irq, Shim.Run (Shim.region b) 0x200002 (BootExitContext.user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      BootIDT.invoke b 129 true
        (supervisor (BootExitSetup.warm b i) (Exit.publish (exec1 .ret z))) i
        (BootTSS.setStack (BootTSS.planned b i) u) gf = some irq ∧
      Incoming irq i ∧ irq.m.mem (irq.r RSP) = 129 ∧
      Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid ∧
      Ready i irq (entry irq) ∧ Scrub.Low.Call (tenant i) (entry irq) :=
  have l := sites_of_checks ok setup
  ⟨⟨l.1,l.2.2.2.1⟩,BootExitSetup.reaches_reset_warm ok exit i u cs gf⟩

end FormLang.Backend.X64SetupCheck

