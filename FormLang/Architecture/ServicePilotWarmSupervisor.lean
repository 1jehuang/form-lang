import FormLang.Architecture.ServicePilotFrameMachine

/-! Tenant A's checked restore path with retained translation state. MOV CR3
invalidates only PCID zero. Absence at every other tag, including the global
TLB tag, is a premise about the preceding machine, not a flush effect. -/
namespace FormLang.Architecture.ServicePilotWarmSupervisor
open Backend.X64 X86 ServicePilotFrame
open ServicePilotFrameMachine (Source supervisor)
open ServicePilotGprRestore (restorePath)
open ServicePilotIretLink (loaded supervisorPath)
open ServicePilotReadyDerive (entered)
open Sys.KBootPages (jobCR3)

/-- Start in supervisor mode with the new frame memory and the preceding
machine's CR3, translation caches and PKRU. No root is preloaded in a GPR. -/
def warm (raw : Nat → Nat) (prev : MSt) : MSt :=
  {supervisor raw with tlb := prev.tlb, psc := prev.psc, cr3 := prev.cr3, pkru := prev.pkru}

variable {b : ByteArray}

private theorem entered_eq {prev : MSt} (ok : ServicePilotOnly.check b) (raw : Nat → Nat)
    (ht : ∀ p, p ≠ 0 → ∀ v, prev.tlb p v = none)
    (hp : ∀ p, p ≠ 0 → ∀ k v, prev.psc p k v = none) (hk : prev.pkru = 0) :
    entered (loaded b (warm raw prev)) 1 = entered (loaded b (supervisor raw)) 1 := by
  have flags : jobCR3 b .a / 2^63 % 2 ≠ 1 ∧ jobCR3 b .a % 2^63 % 4096 = 0 := by
    have cert := ServicePilotOnly.pages ok
    simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at cert
    rw [cert.2 .a (by simp)]
    decide
  have ti : invPcid prev.tlb 0 = invPcid (fun _ _ => none) 0 := by
    funext p v
    unfold invPcid
    split
    · rfl
    · exact ht p ‹p ≠ 0› v
  have pi : pscInv prev.psc 0 = pscInv (fun _ _ _ => none) 0 := by
    funext p k v
    unfold pscInv
    split
    · rfl
    · exact hp p ‹p ≠ 0› k v
  simp only [entered, loaded, warm, supervisor, step, upd, ite_true, ite_eq_right flags.1,
    flags.2, ti, pi, hk]

/-- The decoded load reads the live job record, then MOV CR3 and the checked
restore produce exactly the same machine and IRET result as a cold start. -/
theorem path {x : XSt} {q : Request} {u : Sys.X86Trap.St} {prev : MSt}
    (ok : ServicePilotOnly.check b) (l : Source b x) (small : q.count ≤ 256) (h : Initial q u)
    (ht : ∀ p, p ≠ 0 → ∀ v, prev.tlb p v = none)
    (hp : ∀ p, p ≠ 0 → ∀ k v, prev.psc p k v = none) (hk : prev.pkru = 0) :
    let raw := (build x q).m.mem
    restorePath b raw (warm raw prev) = restorePath b raw (supervisor raw) := by
  intro raw
  have run (k : MSt) : supervisorPath b raw k =
      some (entered (loaded b k) 1, ⟨u.rip, u.cs, u.rflags, 8*u.rsp, u.ss⟩) := by
    rw [h.ip, h.cs, h.flags, h.stack, h.ss]
    exact ServicePilotOnly.path_raw ok raw k (word q) (l.frame_record q small)
      (fun i _ hi => slots x q i hi) (by simp [word])
  simp only [restorePath, run, entered_eq ok raw ht hp hk]

#print axioms path

end FormLang.Architecture.ServicePilotWarmSupervisor
