import FormLang.Stage2.ImportsGuestDfsRequest
import FormLang.Stage2.ImportsGuestDfsReject

/-!
# Simulation of the existing `ProofImports.walk`

Induct on available stack slots, then on the current suffix's list of
references. The recursive calls are made at the actual `next_line` cuts
reached by executing the corresponding prefix. In particular an error
from a child may take precedence over the current file's malformed tail.
-/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports

/-- A successful reference walk still needs the current file's own
locals, or its own bad-import exit. Any prior error is already terminal. -/
def Progress (files : List File) (name : Cells) (stack : Stack) (body : Cells) (bad : Bool)
    (p : Cursor) (s : St) : Except Stop State → Prop
  | .error e => Exit p s e
  | .ok st => if bad then Exit p s .badImport else
      ∃ d t, Run p s B.done t ∧ Done files name stack st body d t

variable {files : List File} {stack : Stack} {name key src rest body : Cells} {bad : Bool}
  {refs : List Cells} {rooms : Nat} {st : State} {result : Except Stop State}
  {d : Trie.Dict} {p q : Cursor} {s t : St}

theorem Progress.pre (first : Run p s q t) (tail : Progress files name stack body bad q t result) :
    Progress files name stack body bad p s result := by
  cases result with
  | error => exact Exit.pre tail first
  | ok =>
    rw [Progress] at tail ⊢
    split
    · rw [ite_eq_left (by assumption)] at tail
      exact Exit.pre tail first
    · rw [ite_eq_right (by assumption)] at tail
      obtain ⟨e,u,run,done⟩ := tail
      exact ⟨e,u,first.trans run,done⟩

private def complete (key src : Cells) (r : Except Stop State) : Except Stop State := do
  let t ← r
  if (parse src).bad then .error .badImport else .ok {t with done := (key,src) :: t.done}

/-- Definitional unfolding of `walk` at a single reference, including its
private `visit` and the fold continuation. No alternate DFS is used. -/
private theorem walk_cons (files : List File) (rooms : Nat) (active : List Cells)
    (st : State) (key : Cells) (refs : List Cells) :
    walk files rooms active st (key :: refs) =
      ((if key ∈ active then .error .cycle
        else if key ∈ stems st.done ∨ key ∈ st.missing then .ok st
        else match rooms with
          | 0 => .error (if st.missing.isEmpty then .depth else .batch st.missing.reverse)
          | n+1 =>
            match files.lookup key with
            | none => .ok {st with missing := key :: st.missing}
            | some src => complete key src (walk files n (key :: active) st (parse src).refs)
        : Except Stop State) >>= fun t => walk files rooms active t refs) := by
  cases rooms <;> rfl

private theorem child_return (outside : key ∉ path name stack)
    (child : Progress files key ((name,rest) :: stack) (parse src).body (parse src).bad
      B.next_line s result)
    (next : ∀ {d t st}, Scan files name stack st rest d t →
      Progress files name stack body bad B.next_line t (walk files rooms (path name stack) st refs)) :
    Progress files name stack body bad B.next_line s
      (complete key src result >>= fun t => walk files rooms (path name stack) t refs) := by
  cases result with
  | error => exact child
  | ok st =>
    rw [Progress] at child
    change Progress _ _ _ _ _ _ _ ((if (parse src).bad then .error .badImport
      else .ok {st with done := (key,src) :: st.done} : Except Stop State) >>= _)
    split at child
    · rename_i invalid; rw [ite_eq_left invalid]; exact child
    · rename_i valid; rw [ite_eq_right valid]
      obtain ⟨e,u,run,done⟩ := child
      obtain ⟨v,pop,scan⟩ := done.pop outside
      exact Progress.pre (run.trans pop) (next scan)

private theorem file_of_lookup (found : files.lookup key = some src) : (key,src) ∈ files := by
  obtain ⟨left,right,rfl,_⟩ := List.lookup_eq_some_iff.mp found
  simp

theorem simulate (ok : Snapshot true files) (cap : rooms + stack.length = 63)
    (a : Scan files name stack st src d s) (parsed : parse src = ⟨refs,body,bad⟩) :
    Progress files name stack body bad B.next_line s (walk files rooms (path name stack) st refs) := by
  induction rooms using Nat.strongRecOn generalizing name stack st src d s refs body bad with
  | ind rooms descend =>
    induction refs generalizing st src d s with
    | nil =>
      change Progress _ _ _ _ _ _ _ (.ok st)
      rw [Progress]
      cases bad with
      | false => exact ⟨d,a.locals parsed⟩
      | true => exact a.malformed parsed
    | cons key refs ih =>
      obtain ⟨e,u,rest,line,b,tail⟩ := a.reference parsed
      apply Progress.pre line
      rw [walk_cons]
      by_cases active : key ∈ path name stack
      · rw [ite_eq_left active]; exact b.activeCycle active
      rw [ite_eq_right active]
      by_cases seen : key ∈ stems st.done ∨ key ∈ st.missing
      · rw [ite_eq_left seen]
        obtain ⟨t,skip,scan⟩ := b.skip active seen
        exact Progress.pre skip (ih scan tail)
      rw [ite_eq_right seen]
      apply Progress.pre (b.new active seen)
      cases rooms with
      | zero => exact b.noSpace (by omega)
      | succ n =>
        have space : stack.length < 63 := by omega
        apply Progress.pre (b.roomLeft space)
        cases found : files.lookup key with
        | none =>
          obtain ⟨t,add,scan⟩ := b.enqueue active
          exact Progress.pre ((b.absent found).trans add) (ih scan tail)
        | some child =>
          obtain ⟨t,push,scan⟩ := b.child ok active (fun h => seen (.inl h)) space (file_of_lookup found)
          have childRun := descend n (Nat.lt_succ_self _) (by rw [List.length_cons]; omega) scan
            (refs := (parse child).refs) (body := (parse child).body) (bad := (parse child).bad) rfl
          exact Progress.pre push (child_return active childRun (fun next => ih next tail))

end FormLang.Stage2.ImportsGuest.Dfs
