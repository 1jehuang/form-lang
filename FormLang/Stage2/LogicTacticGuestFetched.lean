import FormLang.Stage2.LogicTacticGuest
import FormLang.Stage2.LogicParserGuestSource

/-!
# Fetched slot 12 script segment

The named proof and the Form ISA proof have the same cost. The instruction
image is loaded from the code extracted from verified slot 12. Data RAM is
separate, as in `Isa.StepsF`. No native timing, host reset, or physical
integer-overflow claim is made here.
-/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open Isa NamedControl
open NamedScalar (view)
open LogicSource (Bytes)

/-- Start *before* the NUL store and the reload of `tok`. A successful
segment stops before the first header store, not after publication. -/
def Segment (mem : Nat → Nat) (base : Nat) (s : MSt) (q : Cursor) (t : MSt) : Prop :=
  ∃ c, Path B.entry B.end_text (view 23 s) q (view 23 t) c ∧
    StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
      (offset B.entry B.end_text) s (offset B.entry q) t c

private theorem here : Here B.entry B.end_text := by
  refine ⟨B.entry.take Label.end_text.index ++ [.label Label.end_text.bytes], ?_⟩
  rw [List.append_assoc]
  exact Label.end_text.anchor

variable {bs : Artifact.Bytes} {s : MSt} {addr : Bytes → Nat} {gs xs : List Raw}

private theorem simulate (valid : Valid B.entry) (mem : Nat → Nat) (base : Nat)
    {q : Cursor} {u : St} (run : Run B.streams (reset (view 23 s)) q u) :
    ∃ t, Segment mem base s q t ∧ view 23 t = u := by
  obtain ⟨c, path⟩ := (reset_run _).trans run
  obtain ⟨_, t, steps, result⟩ := path.simulate valid here (s := s) rfl
  refine ⟨t, ⟨c, ?_, StepsF.of_steps (fetchW_load mem base program.code) steps⟩, result⟩
  rw [result]; exact path

/-- No script-validity premise, no successful status premise. The token
premise describes the state produced by the two actual `end_text` lines.
At `halt` the offset is exactly the end of the instruction image. -/
theorem fetched_tactics (verified : LinuxSeed.verify bs = true) (mem : Nat → Nat) (base : Nat)
    (streams : Streams (reset (view 23 s)) addr gs xs) :
    LinuxSeed.extract bs 12 = some program.code ∧
    ((¬WellFormed xs ∧ ∃ t, Segment mem base s B.halt t ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0) ∨
      ∃ t ts ind steps, Segment mem base s B.begin_frame t ∧ xs = ts.map Raw.good ∧
        Prepared (reset (view 23 s)) addr (view 23 t) ts ind steps) := by
  obtain ⟨admitted, extracted⟩ := verified_code verified
  refine ⟨extracted, ?_⟩
  rcases streams.tactic_outcome with ⟨ill, u, bad, err, len⟩ | ⟨u, ts, ind, steps, run, eq, post⟩
  · obtain ⟨t, trace, rfl⟩ := simulate admitted.valid mem base bad
    exact .inl ⟨ill, t, trace, err, len⟩
  · obtain ⟨t, trace, rfl⟩ := simulate admitted.valid mem base run
    exact .inr ⟨t, ts, ind, steps, trace, eq, post⟩

theorem halt_offset : offset B.entry B.halt = program.code.length := by
  change offset B.entry [] = (render B.entry).length
  rw [length_render, offset, size, Nat.sub_zero]

end FormLang.Stage2.LogicParserGuest.Tactics
