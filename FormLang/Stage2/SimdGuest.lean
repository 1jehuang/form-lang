import FormLang.Stage2.SimdGuestCall

/-!
# Slot 37 on the two verified reservation runs

The Linux scalar compiler supplies the packet. The physical SIMD return
supplies the words read by the caller. The independent cold run checks
agreement on the payload and installed file, not a second set of inputs.
`ProofVector.Source.both` constructs the common reservation witnesses.
`Both.simd_run` gives execution and `Both.simd_return` covers every actual
return on the staged domain. Caller copy loops and installation are still
counted algorithms, and the host mapping, call ABI and `SimdGuest.Safe`
remain explicit. No claim for malformed packets or calls to port services.
-/
namespace FormLang.Stage2
open Simd.Relocation Simd.Relocation.VectorPlan
open Artifact (Bytes)
open ProofDriver (RAM Same)
open NamedVector (Program)
open LinuxExec (State Steps returnIP)

namespace SimdGuest

/-- Consumer agreement on the **observed** words. Both offsets come from
the physical status cells. The old ISA is used only for the caller bound;
the new ISA and the installed payload are read back after the guest ran. -/
structure Consumed (p : Program) (source cold : RAM) (rows : List (List Nat)) (file : Bytes)
    (out : RAM) : Prop where
  published : Published rows (patched p.image (ProofVector.raw cold)) out
  bound : 0 < out 524285 ∧ out 524285 ≤ (NativeBootstrap.isaSnapshot source).length
  size : out 524287 = out 524285 + (source 5242879 - 5248000)
  isa : readRows out = rows.flatten
  payload : readPayload out = patched p.image (ProofVector.raw source)
  forward : ProofVector.forward p.records p.text.length source = some (rows,readPayload out)
  installed : HostFile.candidate (ProofVector.overlay source (readPayload out)) p.text.length = some file
  installedRV : HostFile.candidate (ProofVector.overlay cold (readPayload out)) p.text.length = some file

end SimdGuest

namespace ProofVector
open NativeTrapRun (World Reliable)
open SimdGuest (Consumed Invocation Published Safe)

variable {files : ProofGate.Files} {q : ProofSource.Plan} {p : Program} {hw : World} {counter : Nat}
  {w : LinuxExec.Window} {x y : State} {seed input image body file : Bytes} {m dirty out : RAM}
  {rows : List (List Nat)} {host : SimdGuest.Host.Window} {a b : State} {start n : Nat}

variable (h : Both seed w x y hw counter p m rows input image body file)
include h

private theorem Both.consume
    (pub : Published rows (patched p.image (raw (LinuxExec.view w y).mem)) out) :
    Consumed p (LinuxExec.view w y).mem m rows file out := by
  obtain ⟨isa,payload⟩ := pub.readback
  refine ⟨h.reservation ▸ pub,?_,?_,isa,payload,?_,?_,?_⟩
  · rw [pub.split]; exact ⟨h.stage.passed.1,h.stage.passed.2.1⟩
  · rw [pub.total,pub.split,h.emit.scalar.size.2,h.stage.limit]
  · rw [payload]; exact h.stage.forward_eq
  · rw [payload]; exact h.installed.candidate
  · rw [payload,h.reservation]; exact h.installedRV.candidate

/-- The compiled reservation plus the actual host input agreement suffice.
The output, the RET, the status, and the absence of dispatch are not inputs. -/
theorem Both.simd_run (src : Source files q p) (ok : LinuxSeed.verify seed = true)
    (entry : SimdGuest.Host.Entry host a) (safe : Safe host a)
    (same : Same (SimdGuest.Host.view host a).mem
      (SimdGuest.stage dirty p.records (LinuxExec.view w y).mem)) :
    ∃ z, Invocation seed host a z ∧
      Consumed p (LinuxExec.view w y).mem m rows file (SimdGuest.Host.view host z).mem := by
  obtain ⟨legal,packet⟩ := SimdGuest.staged src.admitted h.stage h.emit same
  obtain ⟨z,call,pub⟩ := SimdGuest.verified_run ok entry safe legal h.emit.compacted packet
  exact ⟨z,call,h.consume pub⟩

/-- The caller can supply a different RAM representation. Agreement is
needed only inside the observed window, not at unmapped addresses. -/
theorem Both.simd_return (src : Source files q p) (ok : LinuxSeed.verify seed = true)
    (entry : SimdGuest.Host.Entry host a) (safe : Safe host a)
    (same : Same (SimdGuest.Host.view host a).mem
      (SimdGuest.stage dirty p.records (LinuxExec.view w y).mem))
    (addr : LinuxSeed.address seed 37 = some (LinuxSeed.imageBase + start))
    (steps : Steps seed host.env start a returnIP b n)
    (observed : Same out (SimdGuest.Host.view host b).mem) :
    Consumed p (LinuxExec.view w y).mem m rows file out := by
  obtain ⟨legal,packet⟩ := SimdGuest.staged src.admitted h.stage h.emit same
  have pub := SimdGuest.verified_return ok entry safe legal h.emit.compacted packet addr steps
  exact h.consume (pub.same (legal.output_room h.emit.compacted) observed)

/-- A concrete initial state construction, without requiring `Same` as a
premise. It keeps the lower scratch and stack bank arbitrary. -/
theorem Both.simd_install (src : Source files q p) (ok : LinuxSeed.verify seed = true)
    (entry : SimdGuest.Host.Entry host a) :
    let u := SimdGuest.Host.install host a 8500000 (ProofVector.packet p.records (LinuxExec.view w y).mem)
    SimdGuest.Host.Entry host u ∧ (Safe host u →
      ∃ z, Invocation seed host u z ∧
        Consumed p (LinuxExec.view w y).mem m rows file (SimdGuest.Host.view host z).mem) := by
  obtain ⟨prepared,same⟩ := SimdGuest.install_packet entry h.stage
  exact ⟨prepared,fun safe => h.simd_run src ok prepared safe same⟩

omit h in
/-- Starting at the source plan, construct both real scalar compiler
reservations first. Dynamic safety is requested only at the resulting
specific SIMD input, not uniformly over arbitrary corrupted memory. -/
theorem Source.simd (src : Source files q p) (ok : LinuxSeed.verify seed = true)
    (compiler : LinuxExec.Entry w x) (counter : Nat) (reliable : Reliable hw)
    (entry : SimdGuest.Host.Entry host a) :
    ∃ y m rows input image body file,
      Both seed w x y hw counter p m rows input image body file ∧
      let u := SimdGuest.Host.install host a 8500000 (ProofVector.packet p.records (LinuxExec.view w y).mem)
      SimdGuest.Host.Entry host u ∧ (Safe host u →
        ∃ z, Invocation seed host u z ∧
          Consumed p (LinuxExec.view w y).mem m rows file (SimdGuest.Host.view host z).mem) := by
  obtain ⟨_,_,_,_,_,_,_,both⟩ := src.both ok compiler counter reliable
  exact ⟨_,_,_,_,_,_,_,both,both.simd_install src ok entry⟩

end ProofVector
end FormLang.Stage2
