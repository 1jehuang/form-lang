import FormLang.Stage2.ImportsGuestNative
import FormLang.Stage2.ProofDriverMemory
import FormLang.Stage2.ProofInboxLoop

/-! The two sides of one ordinary `compile.form` resolution round. The
snapshot copy stops *before* its last zero. The returned count, not the
capacity of RAM, determines how many cells the caller reads. These lemmas
use the existing inbox reader and batch relation, not a new host model. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open ProofInbox (cursor requests Batch Fits Observations Path)
open LinuxExec (Entry Window view)

variable {s : St} {files : List File} {obs : Observations} {path dir : Path}
  {bs : Artifact.Bytes} {w : Window} {x y : LinuxExec.State}

/-- The last zero can come from the arena reset. No other initial scratch
cell, register or output word is prescribed. -/
theorem Input.of_cursor (large : s.mem 524284 = 524288)
    (copy : At s.mem 2700000 (cursor files).image)
    (clear : s.mem (2700000 + ((cursor files).free - 400000)) = 0) : Input s files := by
  change s.mem (2700000 + (400000 + (cursor files).image.length - 400000)) = 0 at clear
  rw [Nat.add_sub_cancel_left] at clear
  exact ⟨large,At_append.mpr ⟨copy,At_cons.mpr ⟨clear,At_nil _ _⟩⟩⟩

/-- The actual status and counted output span. -/
def response (m : ProofDriver.RAM) : Nat × Cells :=
  (m 524286,ProofDriver.read m 1048576 (m 524287))

theorem Reply.read {value} (reply : Reply s value) :
    response s.mem = ProofImports.publish value := by
  rw [response,reply.status,reply.size,ProofDriver.read_eq reply.data]

theorem Native.read (done : Native bs w x y files) :
    response (view w y).mem = ProofImports.publish (run true files) := done.toReply.read

private theorem fits (snap : Snapshot true files) : Fits files := by
  have room : ((cursor files).image ++ [0]).length ≤ 2097152 := snap.span
  rw [List.length_append,List.length_singleton] at room
  refine ⟨snap.total,?_⟩
  change 400000 + (cursor files).image.length < 2497152
  omega

/-- A zero read back from the actual status cell characterizes complete
resolution and identifies both returned sections on that same machine. -/
theorem Reply.done_iff (reply : Reply s (run true files)) :
    s.mem 524286 = 0 ↔ ∃ imp root, Resolved true files imp root ∧ Result s imp root := by
  constructor
  · intro success
    rw [reply.status] at success
    cases found : run true files with
    | ok pair =>
      obtain ⟨imp,root⟩ := pair
      rw [found] at reply
      exact ⟨imp,root,run_iff.mp found,reply.toPublished⟩
    | error e => rw [found] at success; cases e <;> contradiction
  · rintro ⟨_,_,_,result⟩
    exact result.status

/-- Exact admission of one *whole* retry, reading the slot's real output.
A pending request with a failing path/descriptor/size check cannot produce
an extension, even when earlier names in that batch have succeeded. -/
theorem Reply.retry_iff {t : ProofInbox.Cursor} (reply : Reply s (run true files)) :
    (response s.mem).1 = 1 ∧ requests obs dir (cursor files) (response s.mem).2 = some t ↔
      ∃ more, Batch obs dir files more ∧ t = cursor (files ++ more) := by
  rw [reply.read]
  constructor
  · intro h
    cases found : run true files with
    | ok pair => rw [found] at h; exact absurd h.1 (by cases pair; exact Nat.zero_ne_one)
    | error e =>
      rw [found] at h
      cases e with
      | batch names => exact (ProofInbox.requests_iff (fits (run_batch found).1) found).mp h.2
      | _ => exact absurd h.1 (by decide)
  · rintro ⟨more,batch,rfl⟩
    rw [batch.requested]
    exact ⟨rfl,(ProofInbox.requests_iff batch.fits.prefix batch.requested).mpr ⟨more,batch,rfl⟩⟩

/-- No extra successful resolver or source premise is required at the end
of an accepted inbox trace. The private Linux entry and machine safety
conditions concern this last staged invocation, not the host loop. -/
theorem verified_load_of_safe (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (safe : Safe w x) (loaded : ProofInbox.load obs path = some files)
    (input : Input (named w x) files) :
    ∃ y imp root, Native bs w x y files ∧ Resolved true files imp root ∧
      Result (named w y) imp root := by
  obtain ⟨imp,root,found⟩ := ProofInbox.load_resolve loaded
  have closed := resolve_iff.mp found
  obtain ⟨y,done⟩ := verified_execute_of_safe ok entry safe closed.snapshot input
  exact ⟨y,imp,root,done,closed,done.result closed⟩

end FormLang.Stage2.ImportsGuest
