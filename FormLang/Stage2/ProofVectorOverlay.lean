import FormLang.Stage2.ProofVectorFrame

/-! The install_payload loop is an overwrite, not an append or a new ELF
construction. Read the modified words using the original compiler cursors,
check them as an ordinary candidate and reload the resulting byte stream.
No recognition of vector instructions by the scalar decoder is assumed. -/
namespace FormLang.Stage2.ProofVector
open Backend.Rv64 NativeBootstrap NativePublication Simd.Relocation Simd.Relocation.VectorPlan
open NamedVector (Program)
open Artifact (Bytes)

variable {m : Nat → Nat} {ws : List Nat} {n : Nat} {before file body : Bytes}

/-- Pointwise result of the loop over the supplied patch. Outside this
span read the old RAM, including after the last payload word. -/
def overlay (m : Nat → Nat) (ws : List Nat) (a : Nat) : Nat :=
  if a < NativePass.payload then m a else ws[a - NativePass.payload]?.getD (m a)

theorem outside {a : Nat} (out : a < NativePass.payload ∨ NativePass.payload + ws.length ≤ a) :
    overlay m ws a = m a := by
  unfold overlay
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem inside {i : Nat} (h : i < ws.length) :
    overlay m ws (NativePass.payload + i) = ws[i] := by
  rw [overlay,ite_eq_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem h]
  rfl

theorem size (m : Nat → Nat) (ws : List Nat) : count (overlay m ws) = count m := by
  rw [count,outside (.inl (by decide))]; rfl

theorem changed (len : ws.length = (raw m).length) : raw (overlay m ws) = ws := by
  have equal : (raw (overlay m ws)).length = ws.length := by
    rw [len,raw_length,raw_length,outside (.inl (by decide))]
  apply List.ext_getElem equal
  intro i h k
  rw [raw_at h,inside k]

theorem retained (m : Nat → Nat) (ws : List Nat) :
    (words (overlay m ws)).take 5120 = (words m).take 5120 := by
  apply List.ext_getElem
  · simp only [words,List.length_take,List.length_map,List.length_range,size]
  intro i lt _
  have hi : i < 5120 := Nat.lt_of_lt_of_le lt (List.length_take_le ..)
  simp only [words,List.getElem_take,List.getElem_map,List.getElem_range]
  apply outside
  left
  change 5242880 + i < 5248000
  omega

theorem rewritten (len : ws.length = (raw m).length) :
    words (overlay m ws) = (words m).take 5120 ++ ws := by
  have h := List.take_append_drop 5120 (words (overlay m ws))
  have post := changed len
  unfold raw at post
  rw [retained,post] at h
  exact h.symm

private theorem width (xs : List Nat) : (words32 xs).length = xs.length * 4 := by
  simp [words32,List.length_flatMap,Backend.Rv64.le,List.map_const']

private theorem prefix_size (guard : elfOK m) :
    (words32 ((words m).take 5120)).length = 0x5000 := by
  have enough : 5120 ≤ (words m).length := by
    rw [words,List.length_map,List.length_range,count]
    change 5248000 < m 5242879 ∧ m 5242879 ≤ 5489664 at guard
    change 5120 ≤ m 5242879 - 5242880
    omega
  rw [width,List.length_take,Nat.min_eq_left enough]

theorem recheck (first : HostFile.candidate m n = some before)
    (len : ws.length = (raw m).length) (packed : HostPacking.pack32 ws = some body) :
    HostFile.candidate (overlay m ws) n = some (before.take 0x5000 ++ body) := by
  obtain ⟨form,elf,narrow,rfl⟩ := HostFile.candidate_exact.mp first
  rw [HostPacking.pack32_exact,Artifact.packElf_exact] at packed
  refine HostFile.candidate_exact.mpr ⟨?_,?_,?_,?_⟩
  · unfold formOK
    rw [outside (.inl (by decide))]; exact form
  · unfold elfOK
    rw [outside (.inl (by decide))]; exact elf
  · rw [narrowOK,rewritten len,List.forall_mem_append]
    exact ⟨fun w hit => narrow w (List.take_subset _ _ hit),packed.1⟩
  · have pre := prefix_size elf
    have split : words32 (words m) = words32 ((words m).take 5120) ++ words32 (raw m) := by
      rw [raw,words32,words32,words32,←List.flatMap_append,List.take_append_drop]
    change words32 (words (overlay m ws)) = (words32 (words m)).take 0x5000 ++ body
    rw [split,List.take_left' pre,rewritten len,packed.2]
    exact List.flatMap_append

/-- The actual strict loader checks both sizes in the first page. A patch
that leaves all five prefix pages and the length intact preserves those
checks and the four monitor pages in the mapped segment. -/
theorem reload {img : NativeLoader.Loaded} (old : NativeLoader.load before = some img)
    (head : before.take 0x5000 = file.take 0x5000) (len : before.length = file.length)
    (read : read32 (file.drop 0x5000) = some ws) :
    payloadWords file = some ws ∧ ∃ new, NativeLoader.load file = some new ∧
      new.entry = img.entry ∧ new.base = img.base ∧
      new.segment.take 0x4000 = img.segment.take 0x4000 := by
  have same := congrArg (List.take 4096) head
  rw [List.take_take,List.take_take,Nat.min_eq_left (by decide)] at same
  have segment := congrArg (List.drop 4096) head
  rw [List.drop_take,List.drop_take] at segment
  have size' : (before.drop 4096).length = (file.drop 4096).length := by
    rw [List.length_drop,List.length_drop,len]
  simp only [NativeLoader.load] at old
  split at old
  · rename_i checks
    cases old
    rw [same,size'] at checks
    unfold payloadWords NativeLoader.load
    simp only [ite_eq_left checks,Option.map_some,Option.bind_some,List.drop_drop]
    exact ⟨read,_,rfl,rfl,rfl,segment.symm⟩
  · contradiction

/-- A strict reload, including both size fields, entry, RAM base and all
unchanged monitor pages. The end of the file is *exactly* the returned
packed body, with no stale scalar tail or padding. -/
structure Reloaded (m : Nat → Nat) (ws : List Nat) (n : Nat) (body file : Bytes) : Prop where
  candidate : HostFile.candidate (overlay m ws) n = some file
  same : file.take 0x5000 = (output m).take 0x5000
  length : file.length = (output m).length
  suffix : file.drop 0x5000 = body
  words : payloadWords file = some ws
  loaded : ∃ a b, NativeLoader.load (output m) = some a ∧ NativeLoader.load file = some b ∧
    b.entry = a.entry ∧ b.base = a.base ∧ b.segment.take 0x4000 = a.segment.take 0x4000

theorem reloaded {xs} (commit : Commit m n (compilerImage xs).data.toList)
    (fits : xs.length * 4 ≤ 0xec000) (len : ws.length = (raw m).length)
    (packed : HostPacking.pack32 ws = some body) :
    Reloaded m ws n body ((output m).take 0x5000 ++ body) := by
  have first : HostFile.candidate m n = some (output m) :=
    HostFile.candidate_exact.mpr ⟨commit.valid.1,commit.valid.2.1,commit.valid.2.2.1,rfl⟩
  have post := recheck first len packed
  have span : ((output m).take 0x5000).length = 0x5000 := by
    have elf : 5248000 < m 5242879 := commit.valid.2.1.1
    rw [List.length_take,output_length,count]
    change min 20480 (4 * (m 5242879 - 5242880)) = 20480
    omega
  have equal : ((output m).take 0x5000 ++ body).length = (output m).length := by
    rw [←(HostFile.candidate_exact.mp post).2.2.2,output_length,output_length,size]
  have same := List.take_left' (l₂ := body) span
  have old := NativeLoader.load_compilerImage _ fits
  rw [←commit.valid.2.2.2] at old
  have read := (ProofGate.candidate_payload post).2
  have replace := changed len
  unfold raw at replace
  rw [replace] at read
  obtain ⟨words,b,load,e,bse,s⟩ := reload old same.symm equal.symm read
  exact ⟨post,same,equal,List.drop_left' span,words,_,b,old,load,e,bse,s⟩

open NativeTrapRun

theorem Scalar.reloaded {hw : World} {counter : Nat} {p : Program}
    {rows input image} (r : Scalar hw counter p m)
    (out : Emission p.image (raw m) rows input image body) :
    Reloaded m (patched p.image (raw m)) p.text.length body ((output m).take 0x5000 ++ body) := by
  obtain ⟨_,_,fits,commit⟩ := r.committed
  exact ProofVector.reloaded commit fits out.scalar.size.2 out.payload

end FormLang.Stage2.ProofVector
