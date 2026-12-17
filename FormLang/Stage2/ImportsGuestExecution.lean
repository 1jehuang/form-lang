import FormLang.Stage2.ImportsGuestDfsWalk

/-!
# Concrete execution of `bootstrap/imports.form`

For every admitted large snapshot, with no hypotheses on how DFS or the
machine will finish, execute the actual named file from entry to halt.
The published status, size and every byte agree with `ProofImports.run`.
Admission concerns the snapshot, not the syntax of any source in it.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofImports ProofJobs

variable {s : St} {files : List File} {imports root : Cells}

private theorem dfs {f : File} {fs : List File} (ok : Snapshot true (f :: fs))
    (input : Input s (f :: fs)) (ordinary : rawSys f.2 = false) :
    ∃ t, Run B.entry s B.halt t ∧ Reply t (run true (f :: fs)) := by
  obtain ⟨d,u,entry,a⟩ := normal ok input ordinary
  obtain ⟨v,init,scan⟩ := Dfs.start ok a
  have proof := Dfs.Progress.pre (entry.trans init) (Dfs.simulate ok (rooms := 63) rfl scan
    (refs := (parse f.2).refs) (body := (parse f.2).body) (bad := (parse f.2).bad) rfl)
  rw [run,ite_eq_left (check_iff.mpr ok),ite_eq_right (by rw [ordinary]; decide)]
  dsimp only
  change Dfs.Progress _ _ _ _ _ _ _ (walk (f :: fs) 63 [f.1] {} (parse f.2).refs) at proof
  cases found : walk (f :: fs) 63 [f.1] {} (parse f.2).refs with
  | error e => rw [found] at proof; exact proof
  | ok st =>
    dsimp only
    rw [found,Dfs.Progress] at proof
    split at proof
    · rename_i bad; rw [ite_eq_left bad]; exact proof
    · rename_i clean; rw [ite_eq_right clean]
      obtain ⟨e,w,path,done⟩ := proof
      obtain ⟨t,tail,result⟩ := done.publish
      exact ⟨t,path.trans tail,result⟩

/-- This includes missing names, malformed imports, cycles and depth
refusals, including a depth retry with an earlier pending request. -/
theorem execute (ok : Snapshot true files) (input : Input s files) :
    ∃ t, Run B.entry s B.halt t ∧ Reply t (run true files) := by
  cases files with
  | nil => exact (ok.nonempty rfl).elim
  | cons f fs =>
    cases bypass : rawSys f.2 with
    | false => exact dfs ok input bypass
    | true =>
      obtain ⟨t,path,out⟩ := sys ok input bypass
      rw [run_iff.mpr (.sys ok bypass)]
      exact ⟨t,path,out,fun e => by contradiction⟩

theorem published (ok : Snapshot true files) (input : Input s files) :
    let value := ProofImports.publish (run true files)
    ∃ t, Run B.entry s B.halt t ∧ Published t value.1 value.2 := by
  obtain ⟨t,path,reply⟩ := execute ok input
  exact ⟨t,path,reply.toPublished⟩

/-- `Resolved` is the independent root/DFS derivation. In particular no
size, bounds on emitted text, or successful execution is a premise. -/
theorem resolved (closed : Resolved true files imports root) (input : Input s files) :
    ∃ t, Run B.entry s B.halt t ∧ Result t imports root := by
  obtain ⟨t,path,reply⟩ := execute closed.snapshot input
  rw [run_iff.mpr closed] at reply
  exact ⟨t,path,reply.toPublished⟩

theorem Reply.width (reply : Reply s (run true files)) :
    (ProofImports.publish (run true files)).2.length ≤ 786434 := by
  cases found : run true files with
  | error e =>
    rw [found] at reply
    cases e with
    | batch names => exact Nat.le_trans (reply.batchBound rfl) (by decide)
    | badImport | cycle | depth | badSnapshot => exact Nat.zero_le _
  | ok value =>
    obtain ⟨imp,body⟩ := value
    have bound := (resolve_frame (resolve_iff.mpr (run_iff.mp found))).2.2.2
    rw [found] at bound
    exact bound

end FormLang.Stage2.ImportsGuest
