import FormLang.Stage2.ProofVectorLive
import FormLang.Stage2.ProofVectorInstalled
import FormLang.Machine.Wire

namespace FormLang.Machine.VectorCheck
open Stage2 Simd Simd.Relocation Backend.Rv64

/-- Undo compact control displacements in reservation coordinates. This is
only witness discovery: admission and exact recompaction check the result. -/
private def expand (p : List Row) (i : Nat) (r : Row) : Row :=
  let delta := fun (o : Int) =>
    (oldPC p ((i : Int) + o).toNat : Int) - oldPC p i
  match r with
  | .scalar (.bz d o) => .scalar (.bz d (delta o))
  | .scalar (.jmp o) => .scalar (.jmp (delta o))
  | _ => r

def recover (rows : ByteArray) : Option (List Row) := do
  let ws ← Wire.words rows.data.toList
  let guess ← (List.range (ws.length / 4)).mapM (VectorMixed.fetchRow ws)
  let p := guess.mapIdx (expand guess)
  VectorPlan.admit (VectorPlan.cells p) (Isa.assemble (reserve p))

def image (p : List Row) (raw : List Nat) : Artifact.Bytes :=
  (elf (NativeElf.bootImage (patched p raw))).data.toList

def check (rows file : ByteArray) : Bool :=
  decide (RAM + (file.size - 4096) ≤ DIGITS) &&
    match recover rows with
    | none => false
    | some p =>
      match compact p, Reloc.words (reserve p) with
      | some rs, .ok raw =>
        !usesZeroTemp (reserve p) &&
        HostPacking.pack 8 rs.flatten == some rows.data.toList &&
        HostPacking.pack32 (patched p raw) == some (file.data.toList.drop 0x5000) &&
        image p raw == file.data.toList
      | _, _ => false

theorem fits {rows file : ByteArray} (ok : check rows file = true) :
    NativeTrapRun.Fits file.data.toList := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  simp only [NativeTrapRun.Fits, List.length_drop, Array.length_toList]
  exact of_decide_eq_true ok.1

theorem sound {rows file : ByteArray} (ok : check rows file = true) :
    ∃ p rs raw, recover rows = some p ∧ VectorMixed.Program p rs raw ∧
      image p raw = file.data.toList ∧
      VectorMixed.Correct p rows.data.toList (file.data.toList.drop 0x5000) := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  replace ok := ok.2
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i rs raw hc he
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  obtain ⟨⟨⟨hn,hi⟩,hb⟩,hf⟩ := ok
  have typed : VectorPlan.Valid p := by
    simp only [recover, bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_,_,_,_,hit⟩ := hp
    exact (VectorPlan.admit_iff.mp hit).1
  have prog : VectorMixed.Program p rs raw := ⟨typed,hc,hn,he⟩
  exact ⟨p,rs,raw,hp,prog,hf,VectorMixed.packed_correct prog hi hb⟩

open VectorMixed

/-- From payload entry, under the mixed machine's vector configuration
and scalar RAM contracts. No assumption that the source terminates. -/
theorem execution {rows file : ByteArray} (ok : check rows file = true) :
    let src := unpack 8 rows.data.toList
    let code := unpack 4 (file.data.toList.drop 0x5000)
    ∃ p, recover rows = some p ∧ ∀ e s, Entry e 0 s → ScalarRAM src 0 (observe s) →
      (∀ out, (∃ n, Path (source src) 0 (observe s) p.length out n) ↔
        ∃ q t k, Path (native e code) 0 s q t k ∧ fetch code q = some (.rv .ecall) ∧
          observe t = out) ∧
      (Unbounded (source src) 0 (observe s) ↔ Unbounded (native e code) 0 s) := by
  obtain ⟨p,_,_,hp,_,_,h⟩ := sound ok
  exact ⟨p,hp,fun _ _ entry mem => ⟨fun _ => h.halt_iff entry mem,h.unbounded_iff entry mem⟩⟩

end FormLang.Machine.VectorCheck
