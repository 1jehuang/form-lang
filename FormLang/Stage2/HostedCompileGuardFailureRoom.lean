import FormLang.Stage2.HostedCompileLoadFailureGuard
import FormLang.Stage2.ImportsGuestLineParse
import FormLang.Stage2.ProofInboxClosure

/-! The record arena cannot be the first failing guard on a reached
request. Charge each distinct non-root stem and *both* framing words to
an import line of an already acquired file. This includes the current
field, even when its name is too long to copy or its file is absent. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open Artifact (codes)
open ProofInbox (ReadRounds Root cursor data observations records sibling)
open ProofInbox.Metadata (Inputs)
open ProofImports (File stems raw parse run_batch)
open ProofJobs (Cells)

namespace GuardFailure
open ImportsGuest.Line
open ProofImports (text)

private def charge (names : List Cells) := (names.map (fun name => name.length + 2)).sum

private theorem cons_charge (name : Cells) (names : List Cells) :
    charge (name :: names) = name.length + 2 + charge names := by simp [charge]

private theorem append_charge (xs ys : List Cells) :
    charge (xs ++ ys) = charge xs + charge ys := by simp [charge,List.sum_append]

private theorem charge_le {xs ys : List Cells} (unique : xs.Nodup) (sub : xs ⊆ ys) :
    charge xs ≤ charge ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp unique
    obtain ⟨head,tail⟩ := List.cons_subset.mp sub
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp head
    have cut : xs ⊆ l ++ r := by
      intro n hn
      rcases List.mem_append.mp (tail hn) with hit | hit
      · exact List.mem_append_left _ hit
      rcases List.mem_cons.mp hit with rfl | later
      · contradiction
      · exact List.mem_append_right _ later
    have := ih uniq cut
    rw [append_charge] at this
    rw [cons_charge,append_charge,cons_charge]; omega

private theorem row_charge (row : Cells) (keyEq : key (text row) = ProofSource.ascii "import") :
    (arg (text row)).length + 2 ≤ row.length := by
  have parts := congrArg List.length (words_split (text row))
  have trim := congrArg List.length (trim_split row)
  have kept := congrArg List.length (clean_split row)
  rw [keyEq, List.length_append, List.length_append,
    show (ProofSource.ascii "import").length = 6 from rfl] at parts
  rw [List.length_append,List.length_append] at trim
  rw [List.length_append] at kept
  omega

private theorem parsed_charge (h : History) (src : Cells) :
    charge (remaining h src).refs ≤ src.length := by
  induction src using (measure List.length).wf.induction generalizing h with
  | _ src ih =>
    by_cases empty : src = []
    · rw [empty,remaining_nil]; exact Nat.le_refl _
    obtain ⟨row,rest,r⟩ := Row.get src
    have tail := ih rest (r.shorter empty)
    have skip (k : History) := Nat.le_trans (tail k) (Nat.le_of_lt (r.shorter empty))
    rw [r.remaining_eq]
    split
    · exact skip h
    split
    · rename_i keyEq
      split
      · change charge (_ :: _) ≤ _
        rw [cons_charge]
        exact Nat.le_trans (Nat.add_le_add (row_charge row keyEq) (tail h)) r.bound
      · exact Nat.zero_le _
    · exact skip _

private def refs (fs : List File) := fs.flatMap (fun f => (parse f.2).refs)

private theorem refs_charge (fs : List File) : charge (refs fs) ≤ raw fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    change charge ((parse f.2).refs ++ refs fs) ≤ f.2.length + raw fs
    rw [append_charge]
    exact Nat.add_le_add (parsed_charge {} f.2) ih

private theorem record_length (fs : List File) :
    (records fs).length = charge (stems fs) + raw fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change ((f.1 ++ [0] ++ f.2 ++ [0]) ++ records fs).length =
      charge (f.1 :: stems fs) + (f.2.length + raw fs)
    simp only [List.length_append,List.length_singleton,cons_charge,ih]; omega

variable {obs : ProofInbox.Observations} {q : ProofInbox.Path} {r : Root}
  {files before : List File} {name : Cells} {later : List Cells}

private theorem covered (rounds : ReadRounds obs q r files) :
    r.stem.length ≤ 250 ∧ stems files ⊆ codes r.stem :: refs files := by
  induction rounds with
  | first first =>
    exact ⟨first.valid.size, List.cons_subset.mpr ⟨.head _,List.nil_subset _⟩⟩
  | @retry fs more _ batch ih =>
    refine ⟨ih.1,?_⟩
    simp only [stems,List.map_append,refs,List.flatMap_append]
    intro n hn
    rcases List.mem_append.mp hn with old | new
    · rcases List.mem_cons.mp (ih.2 old) with root | hit
      · exact List.mem_cons.mpr (.inl root)
      · exact .tail _ (List.mem_append_left _ hit)
    · exact .tail _ (List.mem_append_left _ (ProofInbox.batch_refs batch.requested new))

/-- The bound covers a partial batch. The references still come from the
old snapshot but we charge the *new* total body size after the prefix. -/
theorem requestRoom (rounds : ReadRounds obs q r files)
    (asked : ProofImports.run true files = .error (.batch (stems before ++ name :: later))) :
    (cursor (files ++ before)).free + name.length + 2 ≤ 400000 + 252 + raw files + raw (files ++ before) := by
  obtain ⟨stem,old⟩ := covered rounds
  obtain ⟨snap,_,distinct,fresh⟩ := run_batch asked
  have unique : (stems files ++ (stems before ++ name :: later)).Nodup := by
    refine List.nodup_append.mpr ⟨snap.unique,distinct,?_⟩
    rintro a ha b hb rfl
    exact (fresh a hb).2 ha
  have sub : stems files ++ (stems before ++ name :: later) ⊆ codes r.stem :: refs files := by
    intro n hn
    rcases List.mem_append.mp hn with earlier | requested
    · exact old earlier
    · exact .tail _ (ProofInbox.batch_refs asked requested)
  have len := charge_le unique sub
  have bytes := refs_charge files
  rw [append_charge,append_charge,cons_charge,cons_charge,codes,List.length_map] at len
  have names : stems (files ++ before) = stems files ++ stems before := List.map_append
  simp only [cursor,record_length,names,append_charge]
  omega

end GuardFailure

namespace FailedGuard
variable {e : Inputs} {r : Root} {files before : List File} {name : Cells} {later : List Cells}
  (bad : FailedGuard e r files before name later)
include bad

theorem identifier : ProofImports.identifier name = true :=
  ((run_batch bad.asked).2.2.2 _ (List.mem_append_right _ (.head _))).1

variable (rounds : ReadRounds (observations e.env) e.path r files)
include rounds

theorem room : data (cursor (files ++ before)) name < 2497152 - 1 := by
  have fit := (bad.acquired rounds).2
  have := GuardFailure.requestRoom rounds bad.asked
  have := fit.total
  have := (roundFits rounds).total
  unfold data; omega

theorem causes : 250 < name.length ∨ (cursor (files ++ before)).left = 0 ∨
    4096 ≤ (sibling r.dir name).length := by
  have room := bad.room rounds
  have failed := bad.guard
  simp only [ProofInbox.guards,bad.identifier,Bool.true_and,decide_eq_false_iff_not] at failed
  unfold data at room failed
  omega

end FailedGuard
end FormLang.Stage2.HostedCompile.Resolve
