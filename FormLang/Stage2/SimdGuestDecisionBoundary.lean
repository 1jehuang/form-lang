import FormLang.Stage2.SimdGuestDecision

/-!
# Finite prefixes are not the guest input

`runWords` interprets missing relocation entries as zero. In physical RAM
the three counts delimit only the other streams. Removing the final cell
from the *description* of a successfully staged frame is enough to show
why `At` alone cannot identify `runWords` with the guest on every list.
-/
namespace FormLang.Stage2.SimdGuest.Decision
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1
open Host (Window Entry view)

/-- A table without a terminal entry fails the list validator, regardless
of the contents of either image and without assuming a parse. -/
theorem runWords_short {ws isa raw table : List Nat} (short : 4 * table.length ≤ isa.length) :
    runWords (frame ws isa raw table) = none := by
  rw [runWords_frame]
  cases hit : VectorPlan.run ws isa raw (tableState table) with
  | none => rfl
  | some out =>
    obtain ⟨p, _, eq, ok⟩ := VectorPlan.run_iff.mp (Option.isSome_iff_exists.mpr ⟨out, hit⟩)
    have := ok.table_length
    rw [eq, Isa.assemble_length] at short
    omega

def withoutTerminal (p : List Row) (raw : List Nat) :=
  frame (cells p) (Isa.assemble (reserve p)) raw ((nativeTable p).take (reserve p).length)

theorem omitted_terminal {p : List Row} {raw : List Nat} {m : Memory}
    (data : At m 8500000 (reservation p raw)) :
    At m 8500000 (withoutTerminal p raw) ∧ runWords (withoutTerminal p raw) = none := by
  constructor
  · have len : ((nativeTable p).drop (reserve p).length).length = 1 := by
      rw [List.length_drop, table_length]; omega
    obtain ⟨last, tail⟩ := List.length_eq_one_iff.mp len
    have split : reservation p raw = withoutTerminal p raw ++ [last] := by
      rw [← tail]
      simp only [reservation, withoutTerminal, frame, List.cons_append, List.append_assoc,
        List.take_append_drop]
    rw [split] at data
    exact (At_append.mp data).1
  · apply runWords_short
    rw [Isa.assemble_length, List.length_take]
    omega

/-- For every legal installed input the prefix ending just before the
terminal entry is present and rejected by `runWords`, yet the verified
slot actually publishes the full result. A caller must account for the
relocation table rather than infer guest rejection from the short list. -/
theorem native_prefix {bs : Artifact.Bytes} {w : Window} {x : LinuxExec.State}
    {p : List Row} {raw : List Nat} (ok : LinuxSeed.verify bs = true) (entry : Entry w x)
    (input : Input p raw) (data : At (view w x).mem 8500000 (reservation p raw)) :
    At (view w x).mem 8500000 (withoutTerminal p raw) ∧
    runWords (withoutTerminal p raw) = none ∧
    ∃ rows y, runWords (reservation p raw) = some (rows, patched p raw) ∧
      Invocation bs w x y ∧ Posted rows.flatten (patched p raw) (view w y).mem := by
  obtain ⟨short, fail⟩ := omitted_terminal data
  obtain ⟨rows, hit, accept⟩ := legal (verified_code ok).1.lowered input data
  obtain ⟨y, call, post⟩ := (accepted_iff ok entry).mp accept
  exact ⟨short, fail, rows, y, hit, call, post⟩

end FormLang.Stage2.SimdGuest.Decision
