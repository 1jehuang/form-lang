import FormLang.Stage2.HostedCompileCandidateSpec

/-! Readback at the slot 21 boundary, including the actual command store.
The profile, root copy and jobs are preserved, not assumed clean. -/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

variable {s t : St} {h : RAM} {a : Nat}

theorem Copied.request (c : Copied s t) : Layout s (Isa.upd t.mem 9999 21) := by
  refine ⟨At_upd_out c.isa (.inl (by decide)),At_upd_out c.candidate (.inl (by decide)),
    c.base,c.bytes,c.width,c.status,c.saved,c.pointer,c.words,c.quoted,?_⟩
  intro a port output ptr len plen isa elf
  rw [Isa.upd,ite_eq_right port]
  exact c.frame a port output ptr len plen isa elf

theorem Layout.low (l : Layout s h) (small : a < 2100000) (port : a ≠ 9999)
    (output : a < 72 ∨ 76 < a) (ptr : a ≠ 12002) (len : a ≠ 12003) (plen : a ≠ 12014) :
    h a = s.mem a :=
  l.frame a port output ptr len plen (.inl small) (.inl (by omega))

theorem Layout.preserved (l : Layout s h) (lo : 12014 < a) (hi : a < 2100000) :
    h a = s.mem a := l.low hi (by omega) (.inr (by omega)) (by omega) (by omega) (by omega)

theorem Layout.controls (l : Layout s h) :
    h 12000 = s.mem 12000 ∧ h 12001 = s.mem 12001 ∧ h 12004 = s.mem 12004 ∧
    h 12012 = s.mem 12012 ∧ h 12013 = s.mem 12013 ∧ h 79 = s.mem 79 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply l.low <;> decide

theorem Layout.root (l : Layout s h) {xs : List Nat} (src : At s.mem 800000 xs)
    (bound : xs.length ≤ 131072) : At h 800000 xs :=
  At_frame src fun _ lo hi => l.preserved (by omega) (by omega)

theorem Layout.jobs (l : Layout s h) {xs : List Nat} (src : At s.mem 1000000 xs)
    (bound : xs.length ≤ 1048576) : At h 1000000 xs :=
  At_frame src fun _ lo hi => l.preserved (by omega) (by omega)

theorem Layout.body (l : Layout s h) (ok : Valid s) : At h 3705120 (payload s) := by
  have here := l.candidate
  rw [ok.split,At_append,read_length] at here
  exact here.2

/-- The output descriptor selects exactly the copied words. -/
theorem Layout.output (l : Layout s h) : read h (h 72) (h 73 / h 74) = elf s := by
  rw [l.base,l.bytes,l.width,Nat.mul_div_cancel_left _ (by decide)]
  exact read_eq l.candidate

/-- Any list satisfying the physical output descriptor is the same ELF.
Preservation across the proof call is a separate service obligation. -/
theorem Layout.unique (l : Layout s h) {xs : List Nat} (data : At h (h 72) xs)
    (bytes : h 73 = h 74 * xs.length) : xs = elf s := by
  have eq := l.output
  rw [bytes,Nat.mul_div_cancel_left _ (by rw [l.width]; decide),read_eq data] at eq
  exact eq

theorem Layout.projections (l : Layout s h) (ok : Valid s) :
    read h (h 12002) (h 12003) = image s ∧ read h 3705120 (h 12014) = payload s := by
  rw [l.pointer,l.words,l.quoted]
  exact ⟨read_eq l.isa,read_eq (l.body ok)⟩

theorem Layout.snapshot (l : Layout s h) (ok : Valid s) (bound : s.mem 12013 ≤ 131072) :
    ProofDriver.snapshot h = ⟨image s,read s.mem 800000 (s.mem 12013),payload s⟩ := by
  have src := l.root (read_at (len := s.mem 12013)) (by rwa [read_length])
  have eq := read_eq src
  rw [read_length] at eq
  obtain ⟨isa,body⟩ := l.projections ok
  rw [ProofDriver.snapshot,isa,body,l.controls.2.2.2.2.1,eq]

theorem Rejected.low (r : Rejected s t) (small : a < 2100000) (status : a ≠ 75)
    (saved : a ≠ 76) : t.mem a = s.mem a := by
  obtain ⟨_,_,_,frame⟩ := r.stopped
  exact frame a status saved (.inl small) (.inl (by omega))

theorem Rejected.unchanged (r : Rejected s t) :
    t.mem 72 = s.mem 72 ∧ t.mem 73 = s.mem 73 ∧ t.mem 74 = s.mem 74 ∧
    t.mem 12014 = s.mem 12014 ∧ t.mem 9999 = s.mem 9999 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply r.low <;> decide

end FormLang.Stage2.HostedCompile.Candidate
