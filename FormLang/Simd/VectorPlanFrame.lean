import FormLang.Simd.VectorPlanBody
import FormLang.Simd.VectorPlanControl

/-!
# Raw stage-37 SIMD frame

The three lengths count host cells. The relocation table starts immediately
after the widened scalar payload. The guest has no fourth length: a missing
table entry here reads as zero (which cannot satisfy the checks), and no
restriction is placed on data past the terminal entry. `runBytes` requires
complete little-endian u64 cells, as for a snapshot of the input arena.

Theorems below concern final acceptance and the published values. This is a
functional model of `bootstrap/simd.form`, not a proof of execution of its
source or of disjoint buffers, ABI transfers or host publication ordering.
-/
namespace FormLang.Simd.Relocation.VectorPlan
open Stage2 Backend.Rv64

variable {ws isa raw table input : List Nat} {s : Isa.MSt} {p : List Row}

/-- Admission criterion independent of the parsing, grouping, compaction
and patching functions. No premise about the origin of the native data. -/
structure Legal (p : List Row) (raw : List Nat) (s : Isa.MSt) : Prop where
  valid : Valid p
  fields : ∀ ins ∈ reserve p, operands ins = true
  capacity : (Isa.assemble (reserve p)).length ≤ 65536
  edges : Edges p
  header : Header p raw s
  spans : ∀ i r, p[i]? = some r → SpanOK p raw s i r

abbrev Output := List (List Nat) × List Nat

/-- Compact ISA and payload partitions of the window at 9000000. -/
def run (ws isa raw : List Nat) (s : Isa.MSt) : Option Output := do
  let p ← admit ws isa
  let body ← checkBody p raw s
  let rows ← compact p
  return (rows, body)

theorem run_iff : (run ws isa raw s).isSome = true ↔
    ∃ p, ws = cells p ∧ isa = Isa.assemble (reserve p) ∧ Legal p raw s := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨out, hit⟩
    obtain ⟨p, admitted, more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨body, checked, more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rows, emitted, _⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨ok, fields, plan, image, cap⟩ := admit_iff.mp admitted
    obtain ⟨header, spans⟩ := (checkBody_iff ok).mp (Option.isSome_iff_exists.mpr ⟨_, checked⟩)
    have edges := (compact_iff_edges admitted).mp (Option.isSome_iff_exists.mpr ⟨_, emitted⟩)
    exact ⟨p, plan, image, ok, fields, image ▸ cap, edges, header, spans⟩
  · rintro ⟨p, rfl, rfl, ok⟩
    have hit := admit_iff.mpr ⟨ok.valid, ok.fields, rfl, rfl, ok.capacity⟩
    obtain ⟨body, checked⟩ := Option.isSome_iff_exists.mp
      ((checkBody_iff ok.valid).mpr ⟨ok.header, ok.spans⟩)
    obtain ⟨rows, emitted⟩ := Option.isSome_iff_exists.mp ((compact_iff_edges hit).mpr ok.edges)
    exact ⟨(rows, body), by simp [run, hit, checked, emitted]⟩

/-- The three status cells. Rejection cannot publish even a partial ISA. -/
def status : Option Output → Nat × Nat × Nat
  | none => (0, 0, 0)
  | some (rows, body) => (rows.flatten.length, 0, rows.flatten.length + body.length)

private theorem patchRow_step {i : Nat} {r : Row} {chunk : List Nat}
    (hit : patchRow p raw s i r = some chunk) :
    s.mem (s.regs 11 + oldPC p (i+1)) = s.mem (s.regs 11 + oldPC p i) + chunk.length := by
  dsimp only [patchRow] at hit
  split at hit <;> try contradiction
  cases r with
  | scalar ins =>
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i ok
    have pos := ok.1.1
    cases hit
    rw [List.length_take, List.length_drop]; omega
  | vector v =>
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i ok
    have width := ok.1
    have := v.width_pos
    cases hit
    rw [v.patch_length]; omega

private theorem steps_length (chunks : List (List Nat)) (t : Nat → Nat)
    (step : ∀ i c, chunks[i]? = some c → t (i+1) = t i + c.length) :
    t chunks.length = t 0 + chunks.flatten.length := by
  induction chunks generalizing t with
  | nil => rfl
  | cons c rest ih =>
    have next := ih (fun i => t (i+1)) (fun i v src => step (i+1) v src)
    rw [List.length_cons, List.flatten_cons, List.length_append, ← Nat.add_assoc, ← step 0 c rfl]
    exact next

private theorem collected {parts : List (Option (List Nat))} {chunks : List (List Nat)}
    (hit : parts.mapM id = some chunks) : parts = chunks.map some := by
  induction parts generalizing chunks with
  | nil => cases hit; rfl
  | cons part parts ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨x, eq, more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨xs, tail, cons⟩ := Option.bind_eq_some_iff.mp more
    cases cons
    rw [show part = some x from eq, ih tail]; rfl

/-- This does not require the literal widths to match `rvLen`. The raw
table is sufficient, because each span starts at its predecessor's end. -/
theorem checkBody_size {body : List Nat} (hit : checkBody p raw s = some body) :
    Header p raw s ∧ body.length = raw.length := by
  unfold checkBody at hit
  split at hit <;> try contradiction
  rename_i header
  obtain ⟨chunks, got, done⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at done
  split at done <;> try contradiction
  cases done
  have eq := collected got
  have size : chunks.length = p.length := by simpa using congrArg List.length eq.symm
  have sum := steps_length chunks (fun i => s.mem (s.regs 11 + oldPC p i)) (by
    intro i c src
    have slot := congrArg (fun xs => xs[i]?) eq
    simp only [List.getElem?_mapIdx, List.getElem?_map, src, Option.map_some] at slot
    obtain ⟨r, _, checked⟩ := Option.map_eq_some_iff.mp slot
    exact patchRow_step checked)
  rw [size, oldPC_terminal, oldPC_zero, Nat.add_zero, header.2.2.2.2.1, header.2.2.2.2.2] at sum
  refine ⟨header, ?_⟩
  have := header.1
  rw [List.length_append, List.length_singleton]; omega

/-- The host may split the output at the first status word and install
the entire second span without resizing or truncating the original ELF. -/
theorem run_size {rows : List (List Nat)} {body : List Nat}
    (hit : run ws isa raw s = some (rows, body)) :
    8 ≤ rows.flatten.length ∧ rows.flatten.length ≤ isa.length ∧ rows.flatten.length % 4 = 0 ∧
    body.length = raw.length ∧ (rows.flatten ++ body).length ≤ 65536 + 241664 := by
  obtain ⟨p, admitted, more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, checked, rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, compacted, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨ok, _, _, rfl, space⟩ := admit_iff.mp admitted
  obtain ⟨_, _, lower, upper, _⟩ := ok.capacities space
  obtain ⟨header, len⟩ := checkBody_size checked
  have := header.2.1
  rw [List.length_append, (compact_size compacted).2, len]; omega

/-- Present the table's first cell as the base of the scalar `Table` view. -/
def tableState (table : List Nat) : Isa.MSt :=
  ⟨fun _ => 0, fun k => table[k]?.getD 0⟩

theorem Legal.table_length (ok : Legal p raw (tableState table)) :
    (reserve p).length + 1 ≤ table.length := by
  have last := ok.header.2.2.2.2.2
  change table[0 + (reserve p).length]?.getD 0 = 5248000 + (raw.length - 1) at last
  apply Nat.le_of_not_gt
  intro bad
  rw [List.getElem?_eq_none (by omega)] at last
  simp at last
  omega

/-- The exact four consecutive spans supplied by `compile.form` or the
independent RV64 wrapper. The table may include unrelated suffix data. -/
def frame (ws isa raw table : List Nat) : List Nat :=
  ws.length :: isa.length :: raw.length :: (ws ++ (isa ++ (raw ++ table)))

private def cut (n : Nat) (xs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

private theorem cut_iff {n : Nat} {xs front back : List Nat} :
    cut n xs = some (front, back) ↔ n = front.length ∧ xs = front ++ back := by
  constructor
  · intro ok
    unfold cut at ok
    split at ok <;> try contradiction
    rename_i h
    cases ok
    exact ⟨(List.length_take_of_le h).symm, (List.take_append_drop _ _).symm⟩
  · rintro ⟨rfl, rfl⟩
    simp [cut]

/-- Do not silently truncate a declared span to a shorter list. -/
def runWords : List Nat → Option Output
  | n :: m :: k :: xs => do
    let (ws, ys) ← cut n xs
    let (isa, zs) ← cut m ys
    let (raw, table) ← cut k zs
    run ws isa raw (tableState table)
  | _ => none

theorem runWords_frame (ws isa raw table : List Nat) :
    runWords (frame ws isa raw table) = run ws isa raw (tableState table) := by
  have step (front back : List Nat) : cut front.length (front ++ back) = some (front, back) :=
    cut_iff.mpr ⟨rfl, rfl⟩
  simp only [frame, runWords, step, bind, Option.bind_some]

theorem runWords_iff : (runWords input).isSome = true ↔
    ∃ p raw table, input = frame (cells p) (Isa.assemble (reserve p)) raw table ∧
      Legal p raw (tableState table) := by
  constructor
  · intro hit
    unfold runWords at hit
    split at hit <;> try contradiction
    obtain ⟨out, hit⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨⟨ws, ys⟩, h₁, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨isa, zs⟩, h₂, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨raw, table⟩, h₃, done⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at done
    obtain ⟨rfl, rfl⟩ := cut_iff.mp h₁
    obtain ⟨rfl, rfl⟩ := cut_iff.mp h₂
    obtain ⟨rfl, rfl⟩ := cut_iff.mp h₃
    obtain ⟨p, rfl, rfl, ok⟩ := run_iff.mp (Option.isSome_iff_exists.mpr ⟨_, done⟩)
    exact ⟨p, raw, table, rfl, ok⟩
  · rintro ⟨p, raw, table, rfl, ok⟩
    rw [runWords_frame, run_iff]
    exact ⟨p, rfl, rfl, ok⟩

def runBytes (bytes : Artifact.Bytes) : Option Output := (wordsOf bytes).bind runWords

theorem runBytes_iff {bytes : Artifact.Bytes} : (runBytes bytes).isSome = true ↔
    ∃ p raw table, HostPacking.pack 8 (frame (cells p) (Isa.assemble (reserve p)) raw table) =
      some bytes ∧ Legal p raw (tableState table) := by
  constructor
  · intro hit
    obtain ⟨out, hit⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨input, packed, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨p, raw, table, rfl, ok⟩ := runWords_iff.mp (Option.isSome_iff_exists.mpr ⟨_, hit⟩)
    exact ⟨p, raw, table, wordsOf_iff.mp packed, ok⟩
  · rintro ⟨p, raw, table, packed, ok⟩
    rw [runBytes, wordsOf_iff.mpr packed, Option.bind_some, runWords_iff]
    exact ⟨p, raw, table, rfl, ok⟩

/-- The ordinary scalar emitter's actual prefix table, based as in the
native pass. `Reloc.lookup` includes the terminal entry. -/
def nativeTable (p : List Row) : List Nat :=
  (Reloc.layout (reserve p)).toList.map (5248000 + ·)

theorem table_layout (p : List Row) :
    SysReloc.Table (reserve p) NativePass.payload (tableState (nativeTable p)) := by
  intro k hk
  simp [tableState, nativeTable, Reloc.lookup _ _ hk]
  rfl

/-- Given the scalar backend result, the whole native framing and body
check introduce no new rejection mode. No plan, table or slot oracle. -/
theorem runWords_exact (ok : Valid p) (fields : ∀ ins ∈ reserve p, operands ins = true)
    (space : (Isa.assemble (reserve p)).length ≤ 65536) (payload : ScalarPayload p raw) :
    runWords (frame (cells p) (Isa.assemble (reserve p)) raw (nativeTable p)) =
      (compact p).map fun image => (image, patched p raw) := by
  have hit := admit_iff.mpr ⟨ok, fields, rfl, rfl, space⟩
  rw [runWords_frame]
  simp only [run, hit, bind, Option.bind_some, checkBody_exact payload (table_layout p) ok space]
  cases compact p <;> rfl

end FormLang.Simd.Relocation.VectorPlan
