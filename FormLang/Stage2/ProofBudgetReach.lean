import FormLang.Stage2.ProofPortRun

/-!
# No spurious guest dispatch

The proof caller not only invokes all required parsers and checkers:
every such dispatch can be traced back to a seen job. A failed parse
cannot justify a checker call. This reverse direction lets a replay test
inspect the jobs in the driver walk instead of first executing the host.
-/
namespace FormLang.Stage2.HostPort
open NamedScalar (State)
open NamedControl (Cmd)

variable {n : Nat} {p q r : List (Cmd n)} {a b : State n} {es : List Event}

private theorem Step.request_fit (one : Step p q a r b es) (safe : SafeHead q a)
    (fit : Fits a) : ∀ e ∈ es, Bounded e.before := by
  cases one with
  | port _ _ =>
    intro e hit
    cases List.mem_singleton.mp hit
    exact fit.mem.upd _ (fit.eval _ safe.2.1)
  | assign | store | yes | no | jump | label => simp

theorem SafePath.requests (path : SafePath p q a r b es) (fit : Fits a) (reply : Replies es) :
    ∀ e ∈ es, Bounded e.before := by
  induction path with
  | refl => simp
  | step one safe _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with here | there
    · exact one.request_fit safe fit _ here
    exact ih (one.fits safe fit fun _ h => reply _ (List.mem_append_left _ h))
      (fun _ h => reply _ (List.mem_append_right _ h)) _ there

end FormLang.Stage2.HostPort

namespace FormLang.Stage2.HostedProof
open ProofDriver ProofJobs

variable {h : RAM} {io : Ports} {j : Job} {js : List Job} {a k : Nat} {es : List Event}
  {ns : List Cells} {e : Event}

private theorem Printed.command (showed : Printed k a ns es) : ∀ x ∈ es, x.command = 2 := by
  induction showed with
  | nil => simp
  | cons p q r _ ih => exact List.forall_mem_cons.mpr ⟨p.command,List.forall_mem_cons.mpr
      ⟨q.command,List.forall_mem_cons.mpr ⟨r.command,ih⟩⟩⟩

private theorem Reports.command (showed : Reports h j a es) : ∀ x ∈ es, x.command = 2 := by
  unfold Reports at showed
  split at showed
  · simp [showed]
  exact showed.command

private theorem Reset.other (r : Reset e) (guest : GuestCommand e) : False := by
  have := r.command
  unfold GuestCommand at guest
  omega

/-- Inversion including the actual before and after images. -/
theorem Ordered.dispatch (ord : Ordered h io a js es) (hit : e ∈ es) (cmd : GuestCommand e) :
    ∃ j ∈ js, ParseCall h io j e ∨ precheck h io j = 0 ∧ CheckCall h io j e := by
  induction ord with
  | nil => contradiction
  | reject _ _ r p =>
    rcases List.mem_cons.mp hit with rfl|mem
    · exact (r.other cmd).elim
    cases List.mem_singleton.mp mem
    exact ⟨_,.head _,.inl p⟩
  | decline _ ok _ r p s c =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact (r.other cmd).elim
    · exact ⟨_,.head _,.inl p⟩
    · exact (s.other cmd).elim
    exact ⟨_,.head _,.inr ⟨ok,c⟩⟩
  | cons _ yes r p s c logs _ ih =>
    simp only [List.mem_cons,List.mem_append] at hit
    rcases hit with rfl|rfl|rfl|rfl|shown|rest
    · exact (r.other cmd).elim
    · exact ⟨_,.head _,.inl p⟩
    · exact (s.other cmd).elim
    · exact ⟨_,.head _,.inr ⟨(attempt_iff.mp yes).1,c⟩⟩
    · have := logs.command _ shown
      unfold GuestCommand at cmd
      omega
    obtain ⟨job,mem,call⟩ := ih rest
    exact ⟨_,.tail _ mem,call⟩

end FormLang.Stage2.HostedProof
