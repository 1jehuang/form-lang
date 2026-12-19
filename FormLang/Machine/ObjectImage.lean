import FormLang.Machine.ObjectPreamble
import FormLang.Machine.ObjectRows
import FormLang.Machine.ObjectPositions

/-! Completeness of instruction and layout recovery from an emitted .text.
This includes final result moves and the exact RET at the end of the file. -/
namespace FormLang.Machine.ObjectImage
open Obj ObjectSpelling ObjectLayout Isa Backend

variable {m : Mode} {o : Result} {C : List Instr}

private theorem move {h : Homes} {i d : Nat} (u : used h i = true) (small : d < 16) :
    Encoded (.mov d (h i)) := by
  simp [used] at u
  exact regular (i := .movR d (h i)) (d := 0) ⟨small, by omega⟩ rfl

private theorem readback (h : legal m o = true) : Good (moves m o) := by
  cases o with
  | void => simp [moves,Good]
  | one a =>
    cases m with
    | regs f =>
      simp [legal] at h
      by_cases ha : a < 6
      · simp [Good,moves,ha]
        exact move h.1 (by decide)
      · simp [Good,moves,ha]
    | spill =>
      simp [legal,Mode.has] at h
      simp [Good,moves]; exact ObjectStackOps.get (by decide) h
  | pair a b =>
    cases m with
    | regs f =>
      simp [legal] at h
      simp [Good,moves]
      exact ⟨move h.1.2 (by decide), move h.2 (by decide)⟩
    | spill =>
      simp [legal,Mode.has] at h
      simp [Good,moves]
      exact ⟨ObjectStackOps.get (by decide) (by omega), ObjectStackOps.get (by decide) (by omega)⟩

private theorem epilogue_ok (h : legal m o = true) : Good (epilogue m o) := by
  intro i hi
  rcases List.mem_append.mp hi with v | v
  · exact readback h i v
  · exact ObjectPreamble.trailer m i v

private theorem last {file : Bytes} {pre : Octets} (h : legal m o = true)
    (e : file.toList = pre ++ trailer m o) : endOK file m o pre.length = true := by
  have scan := ObjectScan.scanned (pre := pre) (file := file) (rest := [0xc3])
    (by rw [e,trailer, List.append_assoc]) (epilogue_ok h)
  let block := pre ++ (epilogue m o).flatMap op
  have f := ObjectScan.fetch (pre := block) (file := file) (rest := [])
    (by simp [block,e,trailer]) ObjectPreamble.ret
  have sz : file.size = block.length + [0xc3].length := by
    rw [← Array.length_toList,e]; simp [block,trailer,Nat.add_assoc]
  rw [endOK,scan]
  have stop : block.length = pre.length + ((epilogue m o).flatMap op).length := List.length_append
  rw [← stop]
  simp [f,sz]

theorem recover {entry : List Uop} (head : Good entry) (ret : legal m o = true)
    (use : ∀ i ∈ C, usedBy m i = true) (edges : branches C.length 0 C = true)
    (sz : (text m C entry o).size ≤ 1500000) :
    let file := text m C entry o
    let l := address m C entry o
    positionsWith file C m entry = some l ∧ Obj.scan file 0 entry = some (l 0) ∧
    rowsOK file m l C.length 0 C = true ∧ endOK file m o (l C.length) = true := by
  let file := text m C entry o
  let l := address m C entry o
  have e : file.toList = header entry ++ body m l 0 C ++ trailer m o := by simp [file,text,l]
  have s : l 0 = (header entry).length := start _ _ _ _
  have init : Obj.scan file 0 entry = some (l 0) := by
    rw [s]
    simpa [header] using ObjectScan.scanned (pre := []) (file := file)
      (rest := body m l 0 C ++ trailer m o) (by rw [e,List.append_assoc]; rfl) head
  have rows : rowsOK file m l C.length 0 C = true := by
    refine ObjectRows.placed e s (Nat.zero_add _) ?_ ?_ use edges
    · intro j le
      refine Nat.le_trans (bound _ _ le) ?_
      rw [text_size] at sz
      omega
    · intro j i hj
      rw [Nat.zero_add]
      exact ObjectLayout.next _ _ hj
  refine ⟨ObjectPositions.realize init rows ?_,init,rows,?_⟩
  · intro j lt
    exact (outside _ _ lt).trans (text_size entry o).symm
  · have endpos : l C.length = (header entry ++ body m l 0 C).length := by
      rw [List.length_append,body_length]; exact finish _ _
    change endOK file m o (l C.length) = true
    rw [endpos]; exact last ret e

end FormLang.Machine.ObjectImage
