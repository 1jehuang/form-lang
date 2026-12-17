import FormLang.Stage2.HostedProofCuts

/-! Local framing rules. Writes to the command, error word, scratch and
entire guest window may be interleaved. The staged payload, saved image,
job heading, status and constant output fragments have different owners. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h m u : RAM} {j : Job} {a n : Nat} {s t : St}

theorem Preserved.read (pre : Preserved h m) {k len : Nat}
    (lo : 12118 < k) (hi : k + len ≤ 4000000) : At m k (ProofDriver.read h k len) := by
  apply At_frame read_at
  intro i low high
  rw [read_length] at high
  exact pre i (by unfold Protected; omega)

theorem Keep.image (k : Keep h m) (l : Layout h) : At m (h 12002) (snapshot h).image := by
  have := l.image_bound
  have := l.image
  exact k.same.read (by omega) (by omega)

theorem Keep.source (k : Keep h m) (l : Layout h) : At m 800000 (snapshot h).source := by
  have := l.source_bound
  exact k.same.read (by decide) (by omega)

theorem Keep.payload (k : Keep h m) (l : Layout h) : At m 3705120 (snapshot h).payload := by
  have := l.payload_bound
  exact k.same.read (by decide) (by omega)

theorem Keep.sel (k : Keep h m) : m 12012 = h 12012 := k.header _ (by decide)

theorem Keep.transport (k : Keep h m)
    (same : ∀ i, Protected i ∨ 12100 ≤ i ∧ i < 12112 → u i = m i) : Keep h u := by
  refine ⟨fun i hi => (same i (.inl hi)).trans (k.same i hi),At_frame k.fixed ?_⟩
  intro i lo hi
  exact same i (.inr ⟨lo,hi⟩)

theorem Clear.transport (pre : Clear m)
    (same : ∀ i, i = 12005 ∨ 12008 ≤ i ∧ i ≤ 12011 → u i = m i) : Clear u :=
  ⟨(same _ (by decide)).trans pre.verdict,(same _ (by decide)).trans pre.code,
   (same _ (by decide)).trans pre.index,(same _ (by decide)).trans pre.start,
   (same _ (by decide)).trans pre.size⟩

theorem Regs.transport (pre : Regs h n s)
    (regs : ∀ r, r ∈ [R.checked,R.base,R.end,R.image,R.size,R.budget] → t.regs r = s.regs r) :
    Regs h n t :=
  ⟨(regs _ (by decide)).trans pre.checked,(regs _ (by decide)).trans pre.base,
   (regs _ (by decide)).trans pre.end,(regs _ (by decide)).trans pre.image,
   (regs _ (by decide)).trans pre.size,(regs _ (by decide)).trans pre.budget⟩

theorem Live.frame (pre : Live h j a n s)
    (same : ∀ i, i < 16777216 → i ≠ 9999 → i ≠ 12006 → (i < 4000000 ∨ 6000000 ≤ i) →
      t.mem i = s.mem i)
    (regs : ∀ r, r ∈ [R.checked,R.base,R.end,R.image,R.size,R.budget,R.kind,R.count,R.names] →
      t.regs r = s.regs r) : Live h j a n t := by
  refine ⟨pre.keep.transport ?_,pre.clear.transport ?_,pre.regs.transport ?_,
    (regs _ (by decide)).trans pre.kind,(regs _ (by decide)).trans pre.count,
    (regs _ (by decide)).trans pre.names,(same _ (by decide) (by decide) (by decide)
      (by decide)).trans pre.tag⟩
  · intro i hi
    unfold Protected at hi
    apply same <;> omega
  · intro i hi
    apply same <;> omega
  · exact fun r hr => regs r (List.mem_append_left [R.kind,R.count,R.names] hr)

theorem Live.transport (pre : Live h j a n s)
    (same : ∀ i, i < 16777216 → i ≠ 9999 → (i < 4000000 ∨ 6000000 ≤ i) → t.mem i = s.mem i)
    (regs : ∀ r, r ∈ [R.checked,R.base,R.end,R.image,R.size,R.budget,R.kind,R.count,R.names] →
      t.regs r = s.regs r) : Live h j a n t :=
  pre.frame (fun i hi off _ => same i hi off) regs

theorem Active.transport (pre : Active h j a n s)
    (same : ∀ i, i < 16777216 → i ≠ 9999 → i ≠ 12006 → (i < 4000000 ∨ 6000000 ≤ i) →
      t.mem i = s.mem i)
    (regs : ∀ r, r ∈ [R.checked,R.base,R.end,R.image,R.size,R.budget,R.kind,R.count,R.names,
      R.job,R.text,R.stop] → t.regs r = s.regs r) : Active h j a n t := by
  refine ⟨pre.live.frame same ?_,(regs _ (by decide)).trans pre.job,
    (regs _ (by decide)).trans pre.text,(regs _ (by decide)).trans pre.stop⟩
  intro r hr
  exact regs r (List.mem_append_left [R.job,R.text,R.stop] hr)

end FormLang.Stage2.HostedProof
