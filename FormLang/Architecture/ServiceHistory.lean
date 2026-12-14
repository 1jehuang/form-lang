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

/-- A successful byte requires the exact saved word, not just its low byte. -/
def byteExit (f : Receipt.Frame) (v : UInt8) : Prop :=
  f.vector = 129 ∧ f.ok.toNat = 1 ∧ f.value.toNat = v.toNat

private theorem byteExit_iff (s : Samples h) (j : Nat) (v : UInt8) :
    s.terminal j ∧ s.value j = some v ↔ byteExit (s.frame j) v := by
  unfold Samples.value BootFaultPolicy.report
  simp only
  constructor
  · rintro ⟨t,e⟩
    split at e
    · rename_i c
      have valid : Receipt.canonical (s.frame j).ok.toNat (s.frame j).value.toNat :=
        Classical.byContradiction fun bad => t.2 ⟨c.1,bad⟩
      have small : (s.frame j).value.toNat < 256 := by
        unfold Receipt.canonical at valid
        have := c.2
        omega
      refine ⟨c.1,c.2,?_⟩
      rw [← Option.some.inj e, UInt8.toNat_ofNat', Nat.mod_eq_of_lt small]
    · contradiction
  · rintro ⟨vec,ok,val⟩
    refine ⟨⟨?_,fun bad => bad.2 (.inr ⟨ok,by rw [val]; exact v.toBitVec.isLt⟩)⟩,?_⟩
    · simp [BootFaultPolicy.silent,vec]
    · simp [vec,ok,val]

/-- For a byte-valued request, characterize the checked output directly on
retiring frames. Neither a fault nor a noncanonical wide value can stand in
for either byte. Invalid requests intentionally retain the abort semantics. -/
theorem accepts_byte_iff {b uart v} (ok : ServiceCapstone.check b = some uart)
    (result : answer b .a = some v) (s : Samples h) :
    (Receipt.program b).map (fun p => BootFaultPolicy.run p s.frames) = some (uart,.halt 16) ↔
      ∃ n m, stops h = [n,m] ∧ h.caller n = false ∧
        byteExit (s.frame n) v ∧ byteExit (s.frame m) 255 := by
  rw [accepts ok s,result]
  simp only [Samples.Success, ← byteExit_iff]
  constructor <;> rintro ⟨n,m,e,c,a,d⟩
  · exact ⟨n,m,e,c,⟨a,d.2.1⟩,d.1,d.2.2⟩
  · exact ⟨n,m,e,c,a.1,d.1,a.2,d.2⟩

/-- Extra silent samples anywhere in the reporting stream cannot change the
criterion. This does not assume that additional interrupts preserve scheduling. -/
theorem accepts_byte_insert_iff {b uart v} (ok : ServiceCapstone.check b = some uart)
    (result : answer b .a = some v) (s : Samples h) (pre extra post : List Receipt.Frame)
    (cut : pre ++ post = s.frames) (quiet : ∀ f ∈ extra, BootFaultPolicy.silent f) :
    (Receipt.program b).map (fun p => BootFaultPolicy.run p (pre ++ extra ++ post)) =
      some (uart,.halt 16) ↔
      ∃ n m, stops h = [n,m] ∧ h.caller n = false ∧
        byteExit (s.frame n) v ∧ byteExit (s.frame m) 255 := by
  have cert := (gate (admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  rw [← accepts_byte_iff ok result s, Receipt.decoded cert, Option.map_some,
    Option.map_some, BootFaultPolicy.silent_insert pre extra post quiet, cut]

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
