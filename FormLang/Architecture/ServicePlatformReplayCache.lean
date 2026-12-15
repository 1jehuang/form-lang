import FormLang.Architecture.BootByteWalk
import FormLang.Backend.X64Proof

namespace FormLang.Architecture.ServicePlatformReplayCache
open FormLang.Backend.X64

-- Share only byte reads, never translations or the effects of subsequent writes.
def shareRange (m : BootByteWalk.Bytes) (a n : Nat) : {b // b = m} :=
  let bs := Array.ofFn (fun i : Fin n => m (a + i.val))
  ⟨fun j => if h : a ≤ j ∧ j - a < n then bs[j-a]'(by simp [bs]; omega) else m j, by
    funext j
    split
    · simp [bs, Nat.add_sub_of_le (by omega : a ≤ j)]
    · rfl⟩

-- The byte view of a dispatch reconstructs the same aligned word for each
-- of its eight bytes. Share those words before the next byte walk, retaining
-- the original memory for every other address (including unaligned reads).
def shareWords (m : Nat → Nat) (a n : Nat) : {b // b = m} :=
  let ws := Array.ofFn (fun i : Fin n => m (a + 8*i.val))
  let endAddr := a + 8*n
  ⟨fun j => if j < a || endAddr ≤ j then m j else
            let k := (j-a)/8
            if h : k < n ∧ a + 8*k = j then ws[k]'(by simpa [ws] using h.1) else m j, by
    funext j
    split
    · rfl
    dsimp only
    split
    · next h => simp only [ws, Array.getElem_ofFn, h.2]
    · rfl⟩

def shareState (x : XSt) (ranges : List (Nat × Nat)) : {y // y = x} := by
  let m := ranges.foldl (fun (b : {f // f = x.m.mem}) (a,n) =>
    let c := shareWords b.val a n
    ⟨c.val, c.property.trans b.property⟩) ⟨x.m.mem, rfl⟩
  exact ⟨{x with m := {x.m with mem := m.val}}, by rw [m.property]⟩


/-- Share byte windows specified by start address and byte count. -/
def ranges (m : BootByteWalk.Bytes) (windows : List (Nat × Nat)) : {b // b = m} :=
  windows.foldl (fun (b : {f // f = m}) (a,n) =>
    let c := shareRange b.val a n
    ⟨c.val, c.property.trans b.property⟩) ⟨m, rfl⟩

theorem bytes (m : BootByteWalk.Bytes) (windows : List (Nat × Nat)) :
    (ranges m windows).val = m := (ranges m windows).property

theorem words (x : XSt) (windows : List (Nat × Nat)) :
    (shareState x windows).val = x := (shareState x windows).property

end FormLang.Architecture.ServicePlatformReplayCache
