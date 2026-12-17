import FormLang.Stage2.HostedDriverDiagnostic
import FormLang.Stage2.HostedDriverLogNativePacket

/-! The slot-22 stderr packets at their own snapshots. The descriptor list
is valid without byte hypotheses. To copy the payloads from the original
RAM, only the descriptors used on this branch need bounds and stability.
No OS write or return is assumed here. -/
namespace FormLang.Stage2.HostedDriver.Diagnostic
open ProofDriver (read)

/-- Only a named diagnostic needs the prefix literal, the space, and the
name span. A zero or oversized index may leave a zero length in word 12011,
so this condition does not follow just from the error number. -/
structure Inputs (s : St) : Prop where
  line : LogLiteral s.mem (s.regs R.err)
  newline : s.mem 3000 = 10
  introLiteral : (s.regs R.err = 60 ∨ s.regs R.err = 61) →
    LogLiteral s.mem (if s.regs R.err = 60 then 59 else 140)
  space : (s.regs R.err = 60 ∨ s.regs R.err = 61) → s.mem 3001 = 32
  name : (s.regs R.err = 60 ∨ s.regs R.err = 61) →
    Reporting.Buffer s.mem (s.mem 12010) (s.mem 12011)
  stable : (s.regs R.err = 60 ∨ s.regs R.err = 61) →
    ∀ i, i < s.mem 12011 → LogStable (s.mem 12010 + i)

/-- Command 3 and a bounded physical packet at every occurrence, with the
payloads in their actual order. No identification of stderr with stdout. -/
structure PrintReady (s : St) (es : List Event) : Prop where
  command : ∀ e ∈ es, e.command = 3
  packet : ∀ e ∈ es, HostPort.Print.Packet (e.before 9996) (HostPort.Log.text e) e
  bounds : ∀ e ∈ es, HostPort.Print.Bounds (e.before 9996) (HostPort.Log.text e)
  text : es.map HostPort.Log.text = (diagnosticPairs s).map (fun p => read s.mem p.1 p.2)

variable {s t : St} {es : List Event} {m : Mem}

private def Valid (m : Mem) (p : Nat × Nat) : Prop :=
  Reporting.Buffer m p.1 p.2 ∧ ∀ i, i < p.2 → LogStable (p.1 + i)

private theorem literal {id : Nat} (h : LogLiteral m id) :
    Valid m (m (1000 + id), m (2000 + id)) := ⟨h.buffer, h.stable⟩

private theorem one {a : Nat} (small : a < 3010) (byte : m a < 256) : Valid m (a, 1) := by
  have limit : a + 1 ≤ LinuxSeed.hostWords := Nat.le_trans small (by decide)
  have stable : LogStable a := by unfold LogStable; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ 131072 by decide, limit, ?_⟩, ?_⟩
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact byte
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact stable

private theorem Inputs.valid (ok : Inputs s) (p : Nat × Nat) (hit : p ∈ diagnosticPairs s) :
    Valid s.mem p := by
  rcases List.mem_append.mp hit with front | back
  · rw [diagnosticPrefix] at front
    split at front
    · rename_i named
      have blank : Valid s.mem (3001, 1) := one (by decide) (by rw [ok.space named]; decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at front
      rcases front with rfl | rfl | rfl | rfl
      · exact literal (ok.introLiteral named)
      · exact blank
      · exact ⟨ok.name named, ok.stable named⟩
      · exact blank
    · contradiction
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at back
    rcases back with rfl | rfl
    · exact literal ok.line
    · exact one (by decide) (by rw [ok.newline]; decide)

/-- Even for malformed spans the arguments, data at the occurrence and
unchanged return snapshot constitute a packet, not necessarily a safe copy. -/
theorem packet (h : Diagnostic s t es) (e : Event) (hit : e ∈ es) :
    HostPort.Print.Packet (e.before 9996) (HostPort.Log.text e) e := (h.logs e hit).packet (.inr rfl)

/-- The name really is the third request, even if its length is zero. -/
theorem name_event (h : Diagnostic s t es) (named : s.regs R.err = 60 ∨ s.regs R.err = 61) :
    ∃ e, es[2]? = some e ∧ logPair e = (s.mem 12010, s.mem 12011) := by
  have third : (es.map logPair)[2]? = some (s.mem 12010, s.mem 12011) := by
    rw [h.packets, diagnosticPairs, diagnosticPrefix, ite_eq_left named]
    rfl
  rw [List.getElem?_map] at third
  exact Option.map_eq_some_iff.mp third

/-- A missing name blocks the nonempty physical print theorem. It does not
block `fail_diagnostic`, and it does not enable publication. -/
theorem name_positive (h : Diagnostic s t es) (ready : PrintReady s es)
    (named : s.regs R.err = 60 ∨ s.regs R.err = 61) : 0 < s.mem 12011 := by
  obtain ⟨e, pos, pair⟩ := h.name_event named
  have hit := List.mem_of_getElem? pos
  have size : e.before 9997 = s.mem 12011 := congrArg Prod.snd pair
  rw [← size, (ready.packet e hit).len]
  exact (ready.bounds e hit).positive

/-- Uses the shared physical print mechanism for the bytes of each original
buffer, not a synthetic service or a hypothesis about the emitted trace. -/
theorem printReady (h : Diagnostic s t es) (ok : Inputs s) : PrintReady s es := by
  have copied (e : Event) (hit : e ∈ es) :
      HostPort.Print.Bounds (e.before 9996) (HostPort.Log.text e) ∧
      HostPort.Log.text e = read s.mem (e.before 9996) (e.before 9997) := by
    have seen : logPair e ∈ diagnosticPairs s := by
      rw [← h.packets]
      exact List.mem_map_of_mem hit
    obtain ⟨buf, stable⟩ := ok.valid _ seen
    obtain ⟨_, bounded, same⟩ := (h.logs e hit).printReady (.inr rfl)
      (a := e.before 9996) (n := e.before 9997) rfl buf stable
    exact ⟨same.symm ▸ bounded, same⟩
  refine ⟨fun e hit => (h.logs e hit).command, h.packet, fun e hit => (copied e hit).1, ?_⟩
  rw [← h.packets, List.map_map]
  exact List.map_congr_left fun e hit => (copied e hit).2

end FormLang.Stage2.HostedDriver.Diagnostic
