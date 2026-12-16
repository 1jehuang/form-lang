import FormLang.Stage2.LinuxPathCommand

/-! `pathname`, `pack_name`, `parent_path`, and `pack_path` on actual
caller RAM. `HostPath.request` checks the header and runs the bounded
scan through the first NUL. We realize its scratch copy, dot fallback and
terminator as source stores. Even a read copies the nonzero prefix, but
packs the original words. The two write-side commands share one machine. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout ramWords)
open LinuxPort (addr)
open HostPath (Memory Parts)

open Lean in
local macro "pathRows" "[" ss:str,* "]" : term => do
  return quote (ss.getElems.toList.map (fun s => s.getString.toList))

set_option maxRecDepth 20000 in
/-- The remaining path command rows from `pack_name` onward, including
the getrandom guard, hex loop and stage transfer, are pinned by
`LinuxMetadata.site_source`. This finite check covers the preceding scan. -/
theorem scan_source : LinuxPort.lines LinuxFile.source 16 (60 - 16 + 1) = pathRows [
    "registers mode path data size width name p q ch count last left parent fd state prior dev ino created stageDev stageIno",
    "", "[50005] = 0", "[50006] = 0", "[50007] = 1", "[50008] = 0", "mode = [50000]",
    "path = [50001]", "data = [50002]", "size = [50003]", "width = [50004]", "if mode < 1 goto halt",
    "if mode > 5 goto halt", "if size > 8388608 goto halt", "if width == 1 goto pathname",
    "if width == 4 goto pathname", "if width != 8 goto halt", "", "", "", "pathname:", "[50007] = 2",
    "if path < 100000 goto halt", "name = path", "p = path", "scan:", "if p >= 10000000 goto halt",
    "if p >= path + 4096 goto halt", "ch = [p]", "if ch > 255 goto halt", "if ch == 0 goto path_end",
    "[60000 + p - path] = ch", "if ch != 47 goto advance", "name = p + 1", "advance:", "p = p + 1",
    "goto scan", "path_end:", "if p == name goto halt", "if p > name + 255 goto halt",
    "if mode <= 2 goto pack_path", "if [name] != 46 goto pack_name", "if p == name + 1 goto halt",
    "if p != name + 2 goto pack_name", "if [name + 1] == 46 goto halt"] := by
  unfold LinuxPort.lines LinuxFile.source
  rw [String.toList_ofList]
  decide +kernel

/-- The `name` register after the last slash, at `path_end`. -/
def name (m : Memory) (s : Parts) := m 50001 + s.dir.length

def stop (m : Memory) (s : Parts) := m 50001 + s.raw.length

def cut (m : Memory) (s : Parts) := 60000 + name m s - m 50001

def parentEnd (m : Memory) (s : Parts) :=
  if cut m s = 60000 then cut m s + 1 else cut m s

/-- Normalize precisely the three source `p - base + 1` expressions. -/
theorem counts (m : Memory) (s : Parts) :
    stop m s - m 50001 + 1 = s.raw.length + 1 ∧
    stop m s - name m s + 1 = s.name.length + 1 ∧
    parentEnd m s - 60000 + 1 = s.parent.length + 1 := by
  have offset : cut m s = 60000 + s.dir.length := by unfold cut name; omega
  simp only [stop,name,parentEnd,offset,Nat.add_eq_left,List.length_eq_zero_iff,
    Parts.raw,List.length_append,Parts.parent]
  split
  · rename_i empty; simp [empty]
  · omega

/-- Status initialization and the scan's stores before `path_end`.
Copy only nonzero cells. No terminator in the copy is assumed. -/
def scanned (l : Layout) (x : XSt) (s : Parts) : XSt :=
  let y := copy l (copy l x 50005 [0,0,1,0]) 50007 [2]
  copy l y 60000 (ramWords l x (ram l x 50001) s.raw.length)

def parentBuf (l : Layout) (y : XSt) (m : Memory) (s : Parts) : XSt :=
  let p := cut m s
  if p = 60000 then copy l y p [46,0] else copy l y p [0]

variable {file : Bytes} {l : Layout} {f i n : Nat} {x y z : XSt} {s : Parts} {m : Memory}

theorem Launch.copied (h : Launch l f x) (a ws) : Launch l f (copy l x a ws) :=
  ⟨h.bank,h.page,h.df,h.limit,h.base⟩

theorem PackAccess.copied {d b} (h : PackAccess l x d b n) (a ws) :
    PackAccess l (copy l x a ws) d b n := ⟨fun j hj => h.srcMap j hj,fun j hj => h.dstMap j hj⟩

theorem scan_frame (ok : HostPath.request (ram l x) = some s) (away : i < 50005 ∨ 100000 ≤ i) :
    ram l (scanned l x s) i = ram l x i := by
  have small := (HostPath.request_exact.mp ok).2.window.2.1
  rw [scanned,copy_frame _ (by rw [LinuxPack.ramWords_length]; omega),
    copy_frame _ (by simp; omega),copy_frame _ (by simp; omega)]

/-- The snapshot used by the scan and dot guards is not read from an
aliased scratch word, even if caller path and data overlap each other. -/
theorem scan_words (ok : HostPath.request (ram l x) = some s) (offset n : Nat) :
    ramWords l (scanned l x s) (ram l x 50001 + offset) n =
      HostPath.cells (ram l x) (ram l x 50001 + offset) n := by
  have low := (HostPath.request_exact.mp ok).2.window.1
  exact words_eq (x := x) fun _ _ => scan_frame ok (.inr (by omega))

structure ReadPack (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (s : Parts) (z : XSt) : Prop where
  accepted : HostPath.request (ram l x) = some s
  read : ram l x 50000 ≤ 2
  path : Sent file l f (scanned l x s) (pack 51000 (ram l x 50001) (s.raw.length+1)) z (s.raw ++ [0])

theorem read_run (seed : LinuxSeed.verify file = true) (ok : HostPath.request (ram l x) = some s)
    (read : ram l x 50000 ≤ 2) (launch : Launch l f x)
    (maps : PackAccess l x 51000 (ram l x 50001) (s.raw.length+1)) :
    ∃ z, ReadPack file l f x s z := by
  have valid := (HostPath.request_exact.mp ok).2
  have packed := (HostPath.pack_path (HostPath.pathname_exact.mpr valid)).1
  have direct := scan_words ok 0 (s.raw.length+1)
  rw [Nat.add_zero] at direct
  rw [HostPath.pathWords,ite_eq_left read,ite_eq_left read,← direct] at packed
  obtain ⟨lo,small,hi⟩ := valid.window
  have ready : Launch l f (scanned l x s) := ((launch.copied ..).copied ..).copied ..
  have safe : PackAccess l (scanned l x s) 51000 (ram l x 50001) (s.raw.length+1) :=
    ((maps.copied ..).copied ..).copied ..
  obtain ⟨z,cmd⟩ := pack_run seed ready safe (by decide) (by omega) (by omega) packed
  exact ⟨z,ok,read,cmd⟩

theorem ReadPack.full (h : ReadPack file l f x s z) : CString l z (addr 51000) s.raw :=
  ⟨(HostPath.request_exact.mp h.accepted).2.packed_bounds.1,h.path.patch.wrote⟩

def ReadPack.cursor (h : ReadPack file l f x s z) : LinuxMetadata.Cursor :=
  ⟨f,copy l z 50007 [4],h.path.launch.page.read⟩

theorem ReadPack.input (h : ReadPack file l f x s z) : CString l h.cursor.x (addr 51000) s.raw := by
  have len := (HostPath.request_exact.mp h.accepted).2.window.2.1
  apply h.full.keep (lo := 51000) (hi := 52000) _ (by decide) (by unfold addr; omega)
  intro i lo _
  exact copy_frame [4] (.inr (by simpa using (show 50008 ≤ i by omega)))

abbrev NamePack (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (s : Parts) (y : XSt) :=
  Sent file l f (scanned l x s) (pack 52000 (name (ram l x) s) (s.name.length+1)) y (s.name ++ [0])

private theorem pack_name (seed : LinuxSeed.verify file = true)
    (ok : HostPath.request (ram l x) = some s) (launch : Launch l f x)
    (maps : PackAccess l x 52000 (name (ram l x) s) (s.name.length+1)) :
    ∃ y, NamePack file l f x s y := by
  have valid := (HostPath.request_exact.mp ok).2
  have packed := (HostPath.pack_path (HostPath.pathname_exact.mpr valid)).2
  change HostPacking.pack 1 (HostPath.cells (ram l x) (name (ram l x) s)
    (stop (ram l x) s - name (ram l x) s + 1)) = _ at packed
  rw [(counts _ _).2.1,name,← scan_words ok] at packed
  obtain ⟨lo,_,hi⟩ := valid.window
  rw [Parts.raw,List.length_append] at hi
  have small := valid.legal.2.1
  have ready : Launch l f (scanned l x s) := ((launch.copied ..).copied ..).copied ..
  have safe : PackAccess l (scanned l x s) 52000 (name (ram l x) s) (s.name.length+1) :=
    ((maps.copied ..).copied ..).copied ..
  exact pack_run seed ready safe (by decide) (by unfold name; omega) (by omega) packed

private theorem parent_prefix (ok : HostPath.request (ram l x) = some s)
    (h : NamePack file l f x s y) (le : n ≤ s.raw.length) :
    ramWords l y 60000 n = HostPath.cells (ram l x) (ram l x 50001) n := by
  apply List.ext_getElem (by simp [HostPath.cells])
  intro j hj _
  rw [LinuxPack.ramWords_length] at hj
  have small := (HostPath.request_exact.mp ok).2.legal.2.1
  have keep := h.frame (i := 60000+j) (.inr (by omega)) (.inr (by
    simp only [addr,pack,List.length_append,List.length_singleton]; omega))
  have inside : j < (ramWords l x (ram l x 50001) s.raw.length).length := by simp; omega
  rw [scanned,copy_get _ inside] at keep
  simp only [ramWords,List.getElem_map,List.getElem_range] at keep
  simp only [HostPath.cells,ramWords,List.getElem_map,List.getElem_range]
  exact keep

theorem parent_words (ok : HostPath.request (ram l x) = some s) (write : 2 < ram l x 50000)
    (h : NamePack file l f x s y) :
    ramWords l (parentBuf l y (ram l x) s) 60000 (s.parent.length+1) =
      HostPath.pathWords (ram l x) (ram l x 50001) (ram l x 50000) s := by
  have pos : cut (ram l x) s = 60000 + s.dir.length := by unfold cut name; omega
  rw [HostPath.pathWords,ite_eq_right (Nat.not_le.mpr write),parentBuf]
  simp only [cut,name] at pos
  simp only [cut,name,pos,Nat.add_eq_left,Nat.add_sub_cancel_left,List.length_eq_zero_iff,Parts.parent]
  split
  · rename_i empty
    rw [empty,List.length_nil,Nat.add_zero]
    exact copy_words [46,0]
  · rw [ramWords,List.range_succ,List.map_append,List.map_singleton,← ramWords]
    have same : ramWords l (copy l y (60000+s.dir.length) [0]) 60000 s.dir.length =
        ramWords l y 60000 s.dir.length := words_eq fun j lt => copy_frame _ (.inl (by omega))
    rw [same,parent_prefix ok h (by simp [Parts.raw])]
    have term := copy_get (l := l) (x := y) (a := 60000+s.dir.length) (i := 0) [0] (by decide)
    exact congrArg (fun w => HostPath.cells (ram l x) (ram l x 50001) s.dir.length ++ [w]) term

structure WritePack (file : Bytes) (l : Layout) (f : Nat) (x : XSt) (s : Parts)
    (y z : XSt) : Prop where
  accepted : HostPath.request (ram l x) = some s
  write : 2 < ram l x 50000
  target : NamePack file l f x s y
  path : Sent file l f (parentBuf l y (ram l x) s) (pack 51000 60000 (s.parent.length+1)) z
    (s.parent ++ [0])

/-- A raw header and accepted caller path suffice for both transfers.
No success of `measure`, `narrow`, or a later syscall is assumed. -/
theorem write_run (seed : LinuxSeed.verify file = true) (ok : HostPath.request (ram l x) = some s)
    (write : 2 < ram l x 50000) (launch : Launch l f x)
    (target : PackAccess l x 52000 (name (ram l x) s) (s.name.length+1))
    (dir : PackAccess l x 51000 60000 (s.parent.length+1)) :
    ∃ y z, WritePack file l f x s y z := by
  obtain ⟨y,h⟩ := pack_name seed ok launch target
  have valid := (HostPath.request_exact.mp ok).2
  have packed := (HostPath.pack_path (HostPath.pathname_exact.mpr valid)).1
  rw [ite_eq_right (Nat.not_le.mpr write),← parent_words ok write h] at packed
  have small := valid.packed_bounds.2.2.2.2.1
  have ready : Launch l f (parentBuf l y (ram l x) s) := by
    simp only [parentBuf]; split <;> exact h.launch.copied ..
  have prev : PackAccess l (scanned l x s) 51000 60000 (s.parent.length+1) :=
    ((dir.copied ..).copied ..).copied ..
  have safe : PackAccess l (parentBuf l y (ram l x) s) 51000 60000 (s.parent.length+1) := by
    simp only [parentBuf]; split <;> exact (prev.after h).copied ..
  obtain ⟨z,cmd⟩ := pack_run seed ready safe (by decide) (by omega) small packed
  exact ⟨y,z,ok,write,h,cmd⟩

private theorem WritePack.afterName (h : WritePack file l f x s y z)
    (away : 52000 ≤ i) (off : i < 60000 ∨ 100000 ≤ i) : ram l z i = ram l y i := by
  have valid := (HostPath.request_exact.mp h.accepted).2
  have size := valid.packed_bounds.2.2.2.2.1
  have short := valid.window.2.1
  rw [Parts.raw,List.length_append] at short
  rw [h.path.frame (.inr (by omega)) (.inr (by
    simp only [addr,pack,List.length_append,List.length_singleton]; omega))]
  have offset : cut (ram l x) s = 60000 + s.dir.length := by unfold cut name; omega
  simp only [parentBuf,offset]
  split <;> apply copy_frame <;> simp only [List.length_cons,List.length_nil] <;> omega

/-- Neither caller memory nor either two-million-word data window is
changed by scanning and packing the two path slots. -/
theorem WritePack.keeps (h : WritePack file l f x s y z) (hi : 100000 ≤ i) :
    ram l z i = ram l x i := by
  have small := (HostPath.request_exact.mp h.accepted).2.legal.2.1
  rw [h.afterName (by omega) (.inr hi),h.target.frame (.inr (by omega)) (.inr (by
    simp only [addr,pack,List.length_append,List.length_singleton]; omega)),scan_frame h.accepted (.inr hi)]

theorem WritePack.parent (h : WritePack file l f x s y z) : CString l z (addr 51000) s.parent :=
  ⟨(HostPath.request_exact.mp h.accepted).2.packed_bounds.2.1,h.path.patch.wrote⟩

theorem WritePack.basename (h : WritePack file l f x s y z) : CString l z (addr 52000) s.name := by
  have valid := (HostPath.request_exact.mp h.accepted).2
  have small := valid.legal.2.1
  have before : CString l y (addr 52000) s.name :=
    ⟨valid.packed_bounds.2.2.1,h.target.patch.wrote⟩
  exact before.keep (lo := 52000) (hi := 53000)
    (fun _ lo hi => h.afterName lo (.inl (by omega))) (by decide) (by unfold addr; omega)

theorem WritePack.first (h : WritePack file l f x s y z) :
    ram l z (name (ram l x) s) = ram l x (name (ram l x) s) := by
  have low := (HostPath.request_exact.mp h.accepted).2.window.1
  exact h.keeps (by unfold name; omega)

end FormLang.Stage2.LinuxPath
