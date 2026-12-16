import FormLang.Stage2.TermParserGuestWord

/-!
# Slot 10: from an actual Linux return to a named path

Termination is obtained from the observed execution, not from a parser
correctness hypothesis. The lexicographic decrease handles zero-cost labels
including consecutive definitions at the end of a program.
-/
namespace FormLang.Stage2.TermParserGuest
open NamedControl Isa
open NamedScalar (view)

private theorem progress {p rest : Cursor} {l : Cmd 23} (ok : Valid p)
    (here : Here p (l :: rest)) (s : St) : ∃ q u d, Step p (l :: rest) s q u d := by
  have found (x : NamedParse.Bytes) (h : l.uses = some x) : ∃ pre post, p = pre ++ .label x :: post := by
    obtain ⟨before,eq⟩ := here
    have used : x ∈ references p := List.mem_filterMap.mpr ⟨l,by rw [eq]; simp,h⟩
    exact List.mem_iff_append.mp (label_mem.mp (ok.bound x used))
  cases l with
  | label => exact ⟨_,_,_,.label⟩
  | scalar => exact ⟨_,_,_,.scalar⟩
  | jump x =>
    obtain ⟨_,_,loc⟩ := found x rfl
    exact ⟨_,_,_,.jump loc⟩
  | branch a x =>
    obtain ⟨_,_,loc⟩ := found x rfl
    cases e : a.holds s with
    | true => exact ⟨_,_,_,.yes loc e⟩
    | false => exact ⟨_,_,_,.no e⟩

private theorem moves {p q : Cursor} {a b : St} {c : Cost Res} (h : Step B.entry p a q b c) :
    0 < c.get .instr ∨ q.length < p.length := by
  cases h with
  | label | scalar | no => exact .inr (Nat.lt_succ_self _)
  | jump => exact .inl (by decide)
  | yes =>
    left
    simp only [Test.cost,Cost.add_get,gateCost,Bool.or_true,↓reduceIte]
    have : brC.get .instr = 1 := rfl
    omega

variable {initial s t : MSt} {k : Nat}

private theorem last (p : Cursor) : offset p [] = (render p).length := by
  simp only [offset,size,Nat.sub_zero,length_render]

private theorem named {p : Cursor} {s : MSt} {j k : Nat} (ok : Valid B.entry) (safe : Safe initial)
    (here : Here B.entry p) (past : Records program.code 0 initial (offset B.entry p) s j)
    (whole : Records program.code (offset B.entry p) s program.code.length t k) :
    Run p (view 23 s) B.halt (view 23 t) := by
  cases p with
  | nil =>
    have endpc : offset B.entry [] = program.code.length := last B.entry
    rw [endpc] at whole
    rw [whole.finish]
    exact .refl
  | cons l p =>
    obtain ⟨q,u,c,step⟩ := progress ok here (view 23 s)
    obtain ⟨there,mid,path,eq⟩ := step_records step ok here safe past
    obtain ⟨n,tail,cost⟩ := whole.after path
    have rest := named ok safe there (past.trans path) tail
    rw [eq] at rest
    exact Run.step step rest
termination_by (k,p.length)
decreasing_by
  rcases moves step with pos | shorter
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases pos : 0 < c.get .instr
    · exact Prod.Lex.left _ _ (by omega)
    · rw [show c.get .instr = 0 by omega,Nat.zero_add] at cost
      subst_vars
      exact Prod.Lex.right _ shorter

theorem records_named (ok : Valid B.entry) (safe : Safe initial)
    (run : Records program.code 0 initial program.code.length t k) :
    Run B.entry (view 23 initial) B.halt (view 23 t) := by
  have zero : (↑(offset B.entry B.entry) : Int) = 0 := by rw [offset,Nat.sub_self,Int.natCast_zero]
  exact named ok safe ⟨[],rfl⟩ (j := 0) (by rw [zero]; exact .refl) (by rw [zero]; exact run)

open LinuxSeed
variable {bs : Artifact.Bytes} {w : LinuxExec.Window} {x y : LinuxExec.State} {start n : Nat}

/-- All terminal RAM cells, not just the count and flag. -/
theorem verified_return (ok : verify bs = true) (entry : LinuxExec.Entry w x)
    (safe : Safe (LinuxExec.view w x)) (addr : address bs 10 = some (imageBase+start))
    (run : LinuxExec.Steps bs w.env start x LinuxExec.returnIP y n) :
    ∃ u, Run B.entry (view 23 (LinuxExec.view w x)) B.halt u ∧
      ∀ i, i < guestWords → (LinuxExec.view w y).mem i = u.mem i := by
  obtain ⟨_,t,records,ret⟩ := verified_records ok entry addr run
  exact ⟨view 23 t,records_named (verified_guest ok).1 safe records,ret.ram⟩

theorem verified_success (ok : verify bs = true) (entry : LinuxExec.Entry w x)
    (safe : Safe (LinuxExec.view w x)) (addr : address bs 10 = some (imageBase+start))
    (run : LinuxExec.Steps bs w.env start x LinuxExec.returnIP y n)
    (status : (LinuxExec.view w y).mem 524286 = 0) :
    ∃ u, Success B.entry (view 23 (LinuxExec.view w x)) u ∧
      ∀ i, i < guestWords → (LinuxExec.view w y).mem i = u.mem i := by
  obtain ⟨u,path,ram⟩ := verified_return ok entry safe addr run
  exact ⟨u,⟨path,(ram _ (by decide)).symm.trans status⟩,ram⟩

end FormLang.Stage2.TermParserGuest
