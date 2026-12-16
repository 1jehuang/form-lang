import FormLang.Stage2.LogicParserGuest

/-! Forward execution to the script handoff in the *extracted* slot.
Every bounded, NUL-free packet reaches either a zero-length rejection
or the formula-frame prologue. This does not assert that the subsequent
formula, interning or instance-table passes terminate. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost (At)
open ProofDriver ProofJobs
open NamedControl
open NamedScalar (view)
open Isa

variable {s t : St} {text : Cells} {bs : Artifact.Bytes}

theorem front_outcome (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144)
    (nz : 0 ∉ text) : Failed B.entry s ∨
    ∃ goal script r t a gs ts ind steps, text = goal ++ 10 :: script ∧ Slice goal ∧ Slice script ∧
      Scripted s r t goal script a gs ts ind steps := by
  rcases packet_outcome data cap nz with bad | ⟨g,sc,r,a,gs,raw,eq,left,right,lexed⟩
  · exact .inl bad
  rcases lexed.streams.tactic_outcome with ⟨_,bad⟩ | ⟨u,ts,ind,steps,path,canonical,post⟩
  · exact .inl (bad.before lexed.run)
  rw [canonical] at lexed
  exact .inr ⟨g,sc,r,u,a,gs,ts,ind,steps,eq,left,right,lexed,path,post⟩

/-- `Path` and fetched execution include exactly the same cost vector. -/
structure Reached (mem : Mem) (base : Nat) (s : MSt) (q : Cursor) (u : MSt) (c : Cost Res) : Prop where
  named : Path B.entry B.entry (view 23 s) q (view 23 u) c
  fetched : StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
    0 s (offset B.entry q) u c

theorem Run.fetch {s : MSt} {q : Cursor} (run : Run B.entry (view 23 s) q t)
    (valid : Valid B.entry) (mem : Mem) (base : Nat) :
    ∃ u c, Reached mem base s q u c ∧ view 23 u = t := by
  obtain ⟨c,path⟩ := run
  obtain ⟨_,u,steps,result⟩ := path.simulate valid ⟨[],rfl⟩ (s := s) rfl
  have start : offset B.entry B.entry = 0 := Nat.sub_self _
  rw [start] at steps
  exact ⟨u,c,⟨by rw [result]; exact path,StepsF.of_steps (fetchW_load mem base program.code) steps⟩,result⟩

/-- No successful parse or guest return in the hypotheses. The input
may contain no LF, multiple LFs, bad arrows, malformed decimal arguments,
repeated and arbitrarily long names, or unused punctuation. -/
theorem verified_front {s : MSt} (ok : LinuxSeed.verify bs = true)
    (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (mem : Mem) (base : Nat) :
    LinuxSeed.extract bs 12 = some program.code ∧
    ((∃ u c, Reached mem base s B.halt u c ∧ u.mem 524286 ≠ 0 ∧ u.mem 524287 = 0) ∨
      ∃ u c goal script r a gs ts ind steps, Reached mem base s B.begin_frame u c ∧
        text = goal ++ 10 :: script ∧ Slice goal ∧ Slice script ∧
        Scripted (view 23 s) r (view 23 u) goal script a gs ts ind steps) := by
  obtain ⟨admitted,extract⟩ := verified_code ok
  refine ⟨extract,?_⟩
  rcases front_outcome (s := view 23 s) data cap nz with
    ⟨t,bad,failed,zero⟩ | ⟨g,sc,r,t,a,gs,ts,ind,steps,eq,left,right,h⟩
  · obtain ⟨u,c,reached,rfl⟩ := bad.fetch admitted.valid mem base
    exact .inl ⟨u,c,reached,failed,zero⟩
  obtain ⟨u,c,reached,rfl⟩ := h.run.fetch admitted.valid mem base
  exact .inr ⟨u,c,g,sc,r,a,gs,ts,ind,steps,reached,eq,left,right,h⟩

/-- Exactly the word-addressed `parserInput` selected by `proofs.form`,
with arbitrary incoming registers. The no-port translation remains subject
to the dynamic safety obligations of `LinuxExec.verified_named`. -/
theorem verified_driver {h : RAM} {j : Job} {s : MSt} (ok : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (valid : j.valid (large (h 12012)) = true) (staged : s.mem = parserInput h j)
    (mem : Mem) (base : Nat) :
    LinuxSeed.extract bs (parser j.kind) = some program.code ∧
    ((∃ u c, Reached mem base s B.halt u c ∧ u.mem 524286 ≠ 0 ∧ u.mem 524287 = 0) ∨
      ∃ u c goal script r a gs ts ind steps, Reached mem base s B.begin_frame u c ∧
        j.text = goal ++ 10 :: script ∧ Slice goal ∧ Slice script ∧
        Scripted (view 23 s) r (view 23 u) goal script a gs ts ind steps) := by
  obtain ⟨cap,nz⟩ := packet_bounds kind valid
  have data : At s.mem 524288 (j.text ++ [0]) := by rw [staged]; exact special_input.1 kind
  rw [kind]; exact verified_front ok data cap nz mem base

end FormLang.Stage2.LogicParserGuest
