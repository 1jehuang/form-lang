import FormLang.Stage2.SimdGuestDecisionHeader
import FormLang.Stage2.SimdGuestSafety

/-! Transport final observations through the verified slot-37 lowering,
Linux implementation and RET. Safety is discharged by `safe_of_entry`
even for malformed inputs. Neither a caller copy nor a port invocation
is established by the host entry ABI. -/
namespace FormLang.Stage2.SimdGuest.Decision
open SelfHost SelfHost.Stage1
open Host (Window Entry view)
open LinuxExec (State Steps returnIP)

variable {m m' : Memory} {isa payload : List Nat} {v : Verdict} {e : Failure}
  {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}

theorem Posted.readback (h : Posted isa payload m) :
    readRows m = isa ∧ readPayload m = payload := by
  obtain ⟨left, right⟩ := At_append.mp h.output
  rw [readRows, readPayload, h.split, h.total, Nat.add_sub_cancel_left]
  exact ⟨ProofDriver.read_eq left, ProofDriver.read_eq right⟩

theorem Observed.same (h : Observed m v) (eq : ProofDriver.Same m' m) : Observed m' v := by
  cases v with
  | refused => exact Clear.frame h fun a ha => eq a (Nat.lt_of_le_of_lt ha (by decide))
  | accepted isa payload =>
    change Posted isa payload m at h
    have space : 9000000 + (isa ++ payload).length ≤ LinuxSeed.guestWords := by
      have := h.image
      have := h.size
      rw [List.length_append, LinuxSeed.guestWords]
      omega
    exact ⟨At_frame h.output fun a _ ha => eq a (Nat.lt_of_lt_of_le ha space),
      (eq _ (by decide)).trans h.split, (eq _ (by decide)).trans h.status,
      (eq _ (by decide)).trans h.total, h.image, h.size, h.words⟩

theorem Completes.invoke (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (result : Completes B.entry (NamedScalar.view 22 (view w x)) v) :
    ∃ y, Invocation bs w x y ∧ Observed (view w y).mem v := by
  obtain ⟨_, ⟨c, path⟩, observed⟩ := result
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨t, steps, rfl⟩ := NamedControl.lower_correct lower path
  obtain ⟨start, guest⟩ := Host.installed ok
  obtain ⟨n, y, run, ret, costs⟩ := guest.complete entry steps (safe_of_entry ok entry)
  exact ⟨y, ⟨entry, start, n, t, c, guest.address, steps, run, ret, costs⟩, observed.same ret.ram⟩

/-- A rejecting header suffices for a finite, status-clearing RET even
with arbitrary junk after it, arbitrary registers and dirty scratch. -/
theorem verified_header_refusal (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (bad : header (view w x).mem = some e) :
    ∃ y, Invocation bs w x y ∧ Clear (view w y).mem := by
  have h := header_path (NamedScalar.view 22 (view w x))
  change header (NamedScalar.view 22 (view w x)).mem = _ at bad
  rw [bad] at h
  exact Completes.invoke (v := .refused e) ok entry h

/-- A failed range predicate, without assuming which count fails first. -/
theorem verified_resource_refusal (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (bad : let m := (view w x).mem
           m 8500000 < 4 ∨ m 8500000 > 65536 ∨ m 8500001 < 4 ∨ m 8500001 > 65536 ∨
           m 8500002 < 2 ∨ m 8500002 > 241664) :
    ∃ y, Invocation bs w x y ∧ Clear (view w y).mem := by
  cases h : counts (view w x).mem with
  | none => have := counts_ok.mp h; dsimp only at bad; omega
  | some => exact verified_header_refusal ok entry (header_counts h)

end FormLang.Stage2.SimdGuest.Decision
