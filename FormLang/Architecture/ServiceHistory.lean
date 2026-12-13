import FormLang.Architecture.BootTraceSample
import FormLang.Architecture.ServiceIsolation
import FormLang.Architecture.BootReportHistory
import FormLang.Architecture.BootStackSafety
import FormLang.Architecture.BootPeerPause
import FormLang.Backend.X64ResetAccess
import FormLang.Backend.X64QuotaPrice

/-! Public service results and resource bounds on a common dispatch history.
`sampled` consumes vector and slot equality, not a host verdict or a keep
classification. The retirements need not be in A,B order and a final tick
need not yield a report. The host rejects both of those cases. -/
namespace FormLang.Architecture.ServiceHistory
open Backend.X64 BootNativeExecution BootReportHistory ServiceCertificate ServicePolicy

variable {len : Nat} {h : History len}

def sampled (irq : BootIRQBudget.Trace h) (f : Nat → Receipt.Frame)
    (vector : ∀ j, j < len → (f j).vector = BitVec.ofNat 64 ((irq.irq j).m.mem ((irq.irq j).r RSP)))
    (slot : ∀ j, j < len → (f j).slot = address (h.caller j)) : Samples h where
  frame := f
  owner j hj _ := slot j hj
  continuing j hj keep := by
    rw [irq.decision j hj] at keep
    simp only [BootInterrupt.decision,BootInterrupt.keep,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq] at keep
    unfold BootFaultPolicy.silent
    rw [vector j hj]
    rcases keep.1 with hv|⟨hv,_⟩
    · right; rw [hv]; rfl
    · left; rw [hv]; rfl

/-- A completed reporting stream passes the host oracle exactly when its
actual retiring slots are ordered, both reported canonically and both values
match. `uart` is computed by the checked service policy. -/
theorem accepts {b uart} (gateOK : ServiceCapstone.check b = some uart) (s : Samples h) :
    (Receipt.program b).map (fun p => BootFaultPolicy.run p s.frames) = some (uart,.halt 16) ↔
      s.Success (answer b .a) (some 255) := by
  obtain ⟨ok,probe,_⟩ := ServiceCapstone.accepted gateOK
  obtain ⟨valid,_,eq⟩ := admission_iff.mp ok
  rw [eq, peer_reply valid probe]
  exact s.transcript_iff (gate valid).2 _ _

theorem accepted_finished {b uart} (gateOK : ServiceCapstone.check b = some uart) (s : Samples h)
    (out : (Receipt.program b).map (fun p => BootFaultPolicy.run p s.frames) = some (uart,.halt 16)) :
    h.Finished ∧ ∀ j, j < len → h.keep j = false → (s.frame j).vector ≠ 32 := by
  obtain ⟨a,d,pair,_,one,two,_⟩ := (accepts gateOK s).mp out
  refine ⟨finished_iff.mpr ⟨a,d,pair⟩,?_⟩
  intro j hj off tick
  have mem := (mem_stops (h := h)).mpr ⟨hj,off⟩
  simp [pair] at mem
  rcases mem with rfl|rfl
  · exact one.1 (.inl tick)
  · exact two.1 (.inl tick)

/-- The same `irq` drives classification, slot selection and sampling.
Timer samples are counterfactual: their vector proves the row is silent.
Metadata is the loaded pointer/slot pair, not a supplied receipt. -/
def actual {b uart} (ok : ServiceCapstone.check b = some uart)
    (irq : BootIRQBudget.Trace h) (ra : Nat → Nat)
    (loaded : ∀ j, j < len → BootTraceSample.Metadata (irq.irq j) (h.caller j) b) : Samples h := by
  have c := (gate (admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  refine sampled irq (fun j => BootTraceSample.sample (irq.irq j) (ra j)) ?_ ?_
  · intro j hj
    rw [BootTraceSample.agreement (irq.incoming j hj) c (loaded j hj)]
  · intro j hj
    rw [BootTraceSample.agreement (irq.incoming j hj) c (loaded j hj)]

/-- In particular, any accepted service response entails that the last
retirement was not a timer, even when the requested program was invalid. -/
theorem timer_refused {b uart} (ok : ServiceCapstone.check b = some uart)
    (irq : BootIRQBudget.Trace h) (ra : Nat → Nat)
    (loaded : ∀ j, j < len → BootTraceSample.Metadata (irq.irq j) (h.caller j) b)
    {j} (hj : j < len) (tick : irq.timer j) (last : h.keep j = false) :
    BootFaultPolicy.host b (actual ok irq ra loaded).frames = none := by
  have c := (gate (admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  apply (actual ok irq ra loaded).timeout c hj last
  change (BootTraceSample.sample _ _).vector = 32
  rw [BootTraceSample.agreement (irq.incoming j hj) c (loaded j hj)]
  have v : (irq.irq j).m.mem ((irq.irq j).r RSP) = 32 := of_decide_eq_true tick
  rw [v]; rfl

/-- The quota theorem contains four pairs of actual decoded calls. Include
all eight bounds, including stale failures. This is an envelope over the
named slices only, not a clock bound or a count for the entire service. -/
theorem envelope {b uart} (gateOK : ServiceCapstone.check b = some uart)
    (r : Runs b) (keep : Nat → Bool) (fuel : Nat) (enough : 8 ≤ fuel) :
    let initial := BootImageEntry.prepare b
    ∃ run : History (count initial keep fuel), run.keep = keep ∧
      ∀ irq : BootIRQBudget.Trace run, (∀ i, irq.remaining 0 i = ServiceCapstone.ticks b i) →
      run.yields irq.timer (count initial keep fuel) ≤ 2 →
      run.Finished ∧ count initial keep fuel ≤ 8 ∧
      r.k + r.n + 22566 + History.total run.retired (count initial keep fuel) +
        8 * Quota.Price.perCall ≤ 48484 ∧
      ∀ scratch first, ∃ n u v,
        Quota.Price.PairedBudget b scratch (BootPair.initialWord b) n u v first := by
  intro initial
  obtain ⟨run,k,progress⟩ := ServiceCapstone.progress gateOK r keep fuel enough
  refine ⟨run,k,?_⟩
  intro irq bound yields
  obtain ⟨done,calls,cost⟩ := progress irq bound yields
  refine ⟨done,calls,Nat.add_le_add_right cost (8*Quota.Price.perCall),?_⟩
  intro scratch first
  have ok := (ServiceCapstone.accepted gateOK).1
  obtain ⟨n,u,v,start,_,one,two,_⟩ := quotas ok scratch first
  exact ⟨n,u,v,Quota.Price.compose start one two⟩

end FormLang.Architecture.ServiceHistory
