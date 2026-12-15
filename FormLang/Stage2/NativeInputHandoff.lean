import FormLang.Stage2.NativePhysical

/-! Contiguous raw loader bytes, including the terminal zero cell, in
otherwise cleared mapped data RAM. No assumptions about unmapped RAM. -/
namespace FormLang.Stage2.NativePhysical
open Backend.Rv64 NativeMapping NativeBootstrap Front Artifact

private theorem cell_byte (x : UInt8) (d : Nat) (hd : d < 8) :
    [x,0,0,0,0,0,0,0][d]?.getD 0 = digit x.toNat d := by
  cases d with
  | zero => simp [digit]
  | succ d =>
    have h : x.toNat < 256^(d+1) := Nat.lt_of_lt_of_le x.toNat_lt
      (Nat.pow_le_pow_right (by decide : 0 < 256) (by omega : 1 ≤ d+1))
    simp only [digit,Nat.div_eq_of_lt h]
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _+7 => omega

private theorem index (data : Artifact.Bytes) (i d : Nat) (hd : d < 8) :
    (framed data)[8*i+d]?.getD 0 = digit ((codes data)[i]?.getD 0) d := by
  induction data generalizing i with
  | nil =>
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add]; exact cell_byte 0 d hd
    | succ i =>
      have len : (framed []).length = 8 := rfl
      rw [List.getElem?_eq_none (by omega)]
      simp [codes,digit]
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      change ([x,0,0,0,0,0,0,0] ++ framed xs)[d]?.getD 0 = digit x.toNat d
      rw [List.getElem?_append_left (by simpa using hd)]
      exact cell_byte x d hd
    | succ i =>
      change ([x,0,0,0,0,0,0,0] ++ framed xs)[8*(i+1)+d]?.getD 0 = _
      rw [List.getElem?_append_right (by simp; omega)]
      simpa [codes,show 8*(i+1)+d-8 = 8*i+d by omega] using ih i

/-- Raw bytes loaded at the literal production address, with cleared data RAM
outside the file. The leading small-page region is physically disjoint. -/
def snapshot (file : Artifact.Bytes) : NativePhysical.Bytes := fun p =>
  if 0x82400000 ≤ p then file[p-0x82400000]?.getD 0 else 0

theorem framed_injected (data : Artifact.Bytes) :
    Injected (snapshot (framed data)) (codes data) := by
  intro a _ d hd
  have addr : 0x82400000 ≤ wordPA a + d ↔ TXT ≤ a := by
    unfold wordPA BIG_PA DATA_PA RAM TXT
    split <;> omega
  unfold snapshot
  simp only [addr]
  by_cases lower : TXT ≤ a
  · have offset : wordPA a + d - 0x82400000 = 8*(a-TXT)+d := by
      unfold TXT at lower
      unfold wordPA BIG_PA DATA_PA RAM TXT
      split <;> omega
    rw [ite_eq_left lower, offset, index data _ _ hd]
    by_cases upper : a < TXT + (codes data).length
    · rw [ite_eq_left ⟨lower,upper⟩,List.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
      rfl
    · simp [upper,List.getElem?_eq_none (show (codes data).length ≤ a-TXT by omega)]
  · simp [lower,digit]

def readback (m : NativePhysical.Bytes) (n : Nat) : Artifact.Bytes :=
  (List.range n).map fun i => m (0x82400000+i)

def ClearedOutside (m : NativePhysical.Bytes) (n : Nat) : Prop :=
  ∀ a, Mapped a → ∀ d < 8, wordPA a + d < 0x82400000 ∨ 0x82400000+n ≤ wordPA a + d →
    m (wordPA a+d) = 0

private theorem snapshot_eq {m file} (same : readback m file.length = file)
    (clear : ClearedOutside m file.length) {a d} (mapped : Mapped a) (hd : d < 8) :
    m (wordPA a+d) = snapshot file (wordPA a+d) := by
  unfold snapshot
  split
  · by_cases inside : wordPA a+d-0x82400000 < file.length
    · have h := congrArg (fun bs : Artifact.Bytes => bs[wordPA a+d-0x82400000]?) same
      simp [readback, inside] at h
      rw [List.getElem?_eq_getElem inside, ← h, Nat.add_sub_of_le (by omega)]; rfl
    · rw [List.getElem?_eq_none (by omega)]
      exact clear a mapped d hd (by omega)
  · exact clear a mapped d hd (by omega)

theorem input_entry {data file m} (ok : input data = some file)
    (same : readback m file.length = file) (clear : ClearedOutside m file.length) :
    Corresponds m (initialTarget (codes data)) := by
  unfold input at ok
  split at ok
  · cases ok
    apply injected_entry
    · intro a mapped d hd
      rw [snapshot_eq same clear mapped hd]
      exact framed_injected data a mapped d hd
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.lt_trans x.toNat_lt (by decide)
  · cases ok

end FormLang.Stage2.NativePhysical
