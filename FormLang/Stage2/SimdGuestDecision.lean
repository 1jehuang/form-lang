import FormLang.Stage2.SimdGuestDecisionRecord
import FormLang.Stage2.SimdGuestDecisionNative

/-!
# Exact decision for the verified Linux SIMD guest

`check` takes untrusted RAM, not a legal reservation, a termination bound,
a success flag, or a proposed output. `verified` constructs an invocation
and `verified_return` covers every actual return. Rejections carry a
structural diagnostic and clear all three status cells. Accepted segments
are the rows and patched payload read from the returned RAM.

The seed verification, host mapping and entry ABI are explicit. The
source of the input and the semantics of arbitrary scalar code or of the
resulting RVV program are not inferred from slot 37 accepting the packet.
-/
namespace FormLang.Stage2.SimdGuest.Decision
open Host (Entry Window view)
open LinuxExec (State Steps returnIP)
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost

variable {v : Verdict} {m : Memory} {isa payload : List Nat} {bs : Artifact.Bytes}
  {w : Window} {x y : State} {startPC n : Nat}

def Verdict.status : Verdict → Nat × Nat × Nat
  | .refused _ => (0, 0, 0)
  | .accepted rows body => (rows.length, 0, rows.length + body.length)

def Verdict.output : Verdict → Option (List Nat × List Nat)
  | .refused _ => none
  | .accepted rows body => some (rows, body)

theorem Observed.status (h : Observed m v) :
    (m 524285, m 524286, m 524287) = v.status := by
  cases v with
  | refused => exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  | accepted => exact Prod.ext h.split (Prod.ext h.status h.total)

theorem Observed.refused_iff (h : Observed m v) :
    (∃ why, v = .refused why) ↔ m 524287 = 0 := by
  cases v with
  | refused why => exact ⟨fun _ => h.2.2, fun _ => ⟨why, rfl⟩⟩
  | accepted rows body =>
    change Posted rows body m at h
    have := h.image
    refine ⟨?_, ?_⟩
    · rintro ⟨_, bad⟩; contradiction
    · intro bad; rw [h.total] at bad; omega

theorem Observed.accepted_iff (h : Observed m v) :
    v = .accepted isa payload ↔
      m 524287 ≠ 0 ∧ readRows m = isa ∧ readPayload m = payload := by
  cases v with
  | refused => exact ⟨by intro bad; contradiction, fun bad => False.elim (bad.1 h.2.2)⟩
  | accepted rows body =>
    change Posted rows body m at h
    have ne : m 524287 ≠ 0 := by have := h.image; rw [h.total]; omega
    rw [h.readback.1, h.readback.2, and_iff_right ne, Verdict.accepted.injEq]

theorem Observed.output (h : Observed m v) :
    v.output = if m 524287 = 0 then none else some (readRows m, readPayload m) := by
  cases v with
  | refused => rw [ite_eq_left h.2.2]; rfl
  | accepted rows body =>
    obtain ⟨ne, left, right⟩ := h.accepted_iff.mp rfl
    rw [ite_eq_right ne, left, right]; rfl

/-- Exact acceptance and refusal on the actual lowering, including inputs
that are not decomposable into a legal plan and scalar reservation. -/
theorem isa_path {code : List Isa.Instr} (lower : NamedControl.lower B.entry = some code)
    (s : Isa.MSt) : ∃ t c, Isa.Steps code 0 s code.length t c ∧ Observed t.mem (check s.mem) := by
  obtain ⟨_, ⟨c, path⟩, observed⟩ := check_path (NamedScalar.view 22 s)
  obtain ⟨t, steps, rfl⟩ := NamedControl.lower_correct lower path
  exact ⟨t, c, steps, observed⟩

/-- The two decisions agree on existing compiler reservations. This is a
consequence of execution uniqueness, not an invocation of `runWords` by
`check`. In particular it uses neither the caller's desired rows nor RET. -/
theorem legal {p : List Row} {raw : List Nat} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (h : Input p raw)
    (data : At m 8500000 (reservation p raw)) :
    ∃ rows, runWords (reservation p raw) = some (rows, patched p raw) ∧
      check m = .accepted rows.flatten (patched p raw) := by
  let initial : Isa.MSt := ⟨fun _ => 0, m⟩
  obtain ⟨rows, _, hit, ⟨_, path⟩, posted⟩ :=
    SimdGuest.execute (s := NamedScalar.view 22 initial) h data
  obtain ⟨t, steps, rfl⟩ := NamedControl.lower_correct lower path
  obtain ⟨u, _, calculated, observed⟩ := isa_path lower initial
  obtain ⟨rfl, _⟩ := Isa.Steps.det (Isa.fetch_end _) steps calculated
  have size := h.scalar.size.1
  have patch := h.scalar.size.2
  refine ⟨rows, hit, observed.accepted_iff.mpr ⟨?_, posted.readback⟩⟩
  change (NamedScalar.view 22 t).mem 524287 ≠ 0
  rw [posted.total]; omega

/-- For every admissible host entry, even a malformed or mismatched
reservation returns. The safe-ISA condition is a derived fact. -/
theorem verified (ok : LinuxSeed.verify bs = true) (entry : Entry w x) :
    ∃ y, Invocation bs w x y ∧ Observed (view w y).mem (check (view w x).mem) :=
  Completes.invoke ok entry (check_path (NamedScalar.view 22 (view w x)))

/-- The same decision for any observed native return, with no count or
path required to compute it and no assumption of successful publication. -/
theorem verified_return (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (addr : LinuxSeed.address bs 37 = some (LinuxSeed.imageBase + startPC))
    (steps : Steps bs w.env startPC x returnIP y n) :
    Observed (view w y).mem (check (view w x).mem) := by
  obtain ⟨z, call, obs⟩ := verified ok entry
  cases call.unique ok addr steps
  exact obs

theorem of_invocation (ok : LinuxSeed.verify bs = true) (call : Invocation bs w x y) :
    Observed (view w y).mem (check (view w x).mem) := by
  obtain ⟨_, _, _, _, addr, _, steps, _⟩ := call.execution
  exact verified_return ok call.entry addr steps

/-- The decision can use a caller-side representative of the mapped
window. There is no constraint on its values outside that window. -/
theorem observed_same (ok : LinuxSeed.verify bs = true) (call : Invocation bs w x y)
    (same : ProofDriver.Same (view w x).mem m) : Observed (view w y).mem (check m) := by
  let s := {(view w x) with mem := m}
  have link : Host.Rel w x s x := ⟨call.entry, call.entry.rel.regs, same,
    call.entry.rel.keep, call.entry.rel.frame⟩
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  have safe : Backend.Rv64.ReachableSafe program.code LinuxSeed.guestWords 0 s :=
    Safety.reachable (s := s) lower
      ⟨fun i => link.word (r := i.val) (by omega), fun _ ha => link.mword ha⟩
  obtain ⟨t, _, path, obs⟩ := isa_path lower s
  obtain ⟨base, guest⟩ := Host.installed ok
  obtain ⟨_, ⟨_, run, rel⟩, _⟩ := guest.isa path safe (Address.initial _) link
  cases call.unique ok guest.address (run.trans (Host.ret guest.ret rel.toEntry))
  exact obs.same (rel.returned base).ram

theorem verified_same (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (same : ProofDriver.Same (view w x).mem m) :
    ∃ y, Invocation bs w x y ∧ Observed (view w y).mem (check m) := by
  obtain ⟨y, call, _⟩ := verified ok entry
  exact ⟨y, call, observed_same ok call same⟩

/-- Counted writes on arbitrary dirty RAM, not a proof that the caller
executed a copy loop. The list need not contain a valid reservation. -/
theorem verified_install (ok : LinuxSeed.verify bs = true) (entry : Entry w x) {ws : List Nat}
    (room : 8500000 + ws.length ≤ LinuxSeed.guestWords) (fits : ∀ v ∈ ws, v < 2^64) :
    let u := Host.install w x 8500000 ws
    Entry w u ∧ ∃ y, Invocation bs w u y ∧
      Observed (view w y).mem (check (ProofDriver.write (view w x).mem 8500000 ws)) := by
  have placed := entry.rel.install room fits
  exact ⟨placed.toEntry, verified_same ok placed.toEntry placed.ram⟩

/-- A bidirectional criterion for a status-clearing refusal, including
failure after a prefix of the output has already been overwritten. -/
theorem refused_iff (ok : LinuxSeed.verify bs = true) (entry : Entry w x) :
    (∃ why, check (view w x).mem = .refused why) ↔
      ∃ y, Invocation bs w x y ∧ Clear (view w y).mem := by
  constructor
  · rintro ⟨why, reject⟩
    obtain ⟨y, call, obs⟩ := verified ok entry
    rw [reject] at obs
    exact ⟨y, call, obs⟩
  · rintro ⟨y, call, clear⟩
    exact (of_invocation ok call).refused_iff.mpr clear.2.2

/-- No external compact-image witness is needed. On success both spans
are determined by the initial RAM, including all patched vector words. -/
theorem accepted_iff (ok : LinuxSeed.verify bs = true) (entry : Entry w x) :
    check (view w x).mem = .accepted isa payload ↔
      ∃ y, Invocation bs w x y ∧ Posted isa payload (view w y).mem := by
  constructor
  · intro accept
    obtain ⟨y, call, obs⟩ := verified ok entry
    rw [accept] at obs
    exact ⟨y, call, obs⟩
  · rintro ⟨y, call, post⟩
    have positive := post.image
    exact (of_invocation ok call).accepted_iff.mpr ⟨by rw [post.total]; omega, post.readback⟩

end FormLang.Stage2.SimdGuest.Decision
