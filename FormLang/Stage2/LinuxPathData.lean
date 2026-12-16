import FormLang.Stage2.LinuxPathOpening

/-! Close the caller interval between `pack_path` and `directory` for
`HostPath.prepare`. The measure stack, both inclusive tail clears, the
slots and command 5 (unless count is zero) precede the directory call.
No disjointness between the caller's input data and its path is needed:
both are read-only. No frame over preexisting path bytes is supplied. -/
namespace FormLang.Stage2.LinuxPath
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout Mapped ramWords packRequest)
open LinuxPort (addr)
open LinuxMetadata (Cursor)
open HostPath (Memory Parts Admitted)
open HostPacking (measure Span)

open Lean in
local macro "dataRows" "[" ss:str,* "]" : term => do
  return quote (ss.getElems.toList.map (fun s => s.getString.toList))

-- Complete the source regions between the path and directory checks of
-- LinuxMetadata.site_source. Only fixed source spelling is computed.
set_option maxRecDepth 20000 in
theorem data_source :
    LinuxPort.lines LinuxFile.source 97 (133 - 97 + 1) = dataRows ["", "", "", "measure:",
      "[50007] = 3", "if data < 100000 goto halt", "if data >= 10000000 goto halt", "p = 50020",
      "q = width", "powers:", "if q > size goto divide", "[p] = q", "p = p + 1", "q = q + q",
      "goto powers", "divide:", "left = size", "count = 0", "last = 0", "bit:",
      "if p == 50020 goto measured", "p = p - 1", "count = count + count", "if left < [p] goto shifted",
      "left = left - [p]", "count = count + 1", "shifted:", "if [p] != 8 goto bit", "last = count",
      "goto bit", "measured:", "if left != 0 goto halt", "if data + count > 10000000 goto halt",
      "if mode > 2 goto narrow", "", "", "[50007] = 4"] ∧
    LinuxPort.lines LinuxFile.source 175 (200 - 175 + 1) = dataRows ["", "", "", "narrow:",
      "[10000000 + last] = 0", "[12000000 + last] = 0", "if count == 0 goto directory",
      "if width == 8 goto pack_data", "q = 255", "if width == 1 goto check_data", "q = 4294967295",
      "check_data:", "p = data", "check_word:", "if [p] > q goto halt", "p = p + 1",
      "if p < data + count goto check_word", "pack_data:", "[9995] = 10000000", "[9996] = data",
      "[9997] = count", "[9998] = width", "[9999] = 5", "", "", ""] := by
  unfold LinuxPort.lines LinuxFile.source
  rw [String.toList_ofList]
  decide +kernel

def clear (l : Layout) (z : XSt) (m : Memory) (span : Span) : XSt :=
  let u := copy l (copy l z 50007 [3]) 50020 (HostPacking.powers (m 50003) (m 50004))
  copy l (copy l u (10000000+span.last) [0]) (12000000+span.last) [0]

def DataAccess (l : Layout) (x : XSt) (m : Memory) : Prop :=
  ∀ span, measure (m 50002) (m 50003) (m 50004) = some span → span.count ≠ 0 →
    Mapped l x (addr (m 50002)) (8*span.count) false ∧ Mapped l x (addr 10000000) (m 50003) true

/-- `[50007] = 6` precedes the metadata preparation. A zero-count
request reaches it without issuing a synthetic launcher command. -/
def DataRun (file : Bytes) (l : Layout) (f : Nat) (z : XSt) (m : Memory) (src : Bytes)
    (v : Cursor) : Prop :=
  ∃ span w, measure (m 50002) (m 50003) (m 50004) = some span ∧
    HostPacking.pack (m 50004) (ramWords l (clear l z m span) (m 50002) span.count) = some src ∧
    v.frame = f ∧ v.x = copy l w 50007 [6] ∧
    if span.count = 0 then w = clear l z m span
    else Sent file l f (clear l z m span) (packRequest (m 50002) (m 50004) span) w src

variable {file src : Bytes} {l : Layout} {m : Memory} {s : Parts} {f i : Nat} {x y z : XSt}
  {span : Span} {v : Cursor}

/-- The bounded powers table and both tail clears leave path slots and
caller data untouched. -/
theorem clear_keeps (span : Span) (head : HostPath.Header m) (lo : 51000 ≤ i)
    (hi : i < 10000000) : ram l (clear l z m span) i = ram l z i := by
  have bound := HostPacking.powers_bound head.2.2.1 head.2.2.2
  rw [clear,copy_frame _ (.inl (by omega)),copy_frame _ (.inl (by omega)),
    copy_frame _ (.inr (by omega)),copy_frame _ (.inr (by simp; omega))]

/-- The two serialized path commands retain all preexisting data hits. -/
theorem WritePack.mapped {a n wr} (h : WritePack file l f x s y z)
    (src : Mapped l x a n wr) : Mapped l z a n wr := by
  have read : Mapped l (scanned l x s) a n wr := fun j hj => src j hj
  have keep := h.target.mapped read
  apply h.path.mapped
  simp only [parentBuf]; split <;> exact fun j hj => keep j hj

private theorem data_command (seed : LinuxSeed.verify file = true) (start : Launch l f z)
    (measured : measure (m 50002) (m 50003) (m 50004) = some span)
    (mapped : Mapped l z (addr (m 50002)) (8*span.count) false ∧
      Mapped l z (addr 10000000) (m 50003) true)
    (packed : HostPacking.pack (m 50004) (ramWords l z (m 50002) span.count) = some src) :
    ∃ w, Sent file l f z (packRequest (m 50002) (m 50004) span) w src := by
  let q := packRequest (m 50002) (m 50004) span
  obtain ⟨_,width,lo,_,_,size,_⟩ := HostPacking.measure_exact.mp measured
  obtain ⟨bounds,_,apart⟩ := LinuxPack.measured_bounds measured
  obtain ⟨entry,cmd⟩ := start.entry_width bounds width
  have args : ramWords l (issue f z q) (m 50002) span.count = ramWords l z (m 50002) span.count :=
    words_eq fun _ _ => issue_frame start.bank (.inr (by omega))
  rw [← args] at packed
  have buffers : LinuxPack.Buffers l (issue f z q) (addr (m 50002)) (addr 10000000)
      (8*span.count) (m 50004*span.count) := by
    rw [← size]; exact ⟨fun j hj => mapped.1 j hj,fun j hj => mapped.2 j hj,.inl apart⟩
  obtain ⟨w,run,stable,cursor,patch⟩ := LinuxPack.pack seed entry rfl bounds buffers packed
  refine ⟨w,start,entry,cmd,run,stable,?_,patch⟩
  obtain ⟨first,last⟩ := LinuxPack.Request.pack_dims (q := q) rfl width
  rw [first,last]
  rw [HostPacking.pack_length packed,LinuxPack.ramWords_length] at cursor
  exact cursor

/-- The measured source after all path and scratch stores is exactly the
caller's original data span. -/
theorem WritePack.source (h : WritePack file l f x s y z)
    (measured : measure (ram l x 50002) (ram l x 50003) (ram l x 50004) = some span) :
    ramWords l (clear l z (ram l x) span) (ram l x 50002) span.count =
      HostPath.cells (ram l x) (ram l x 50002) span.count := by
  obtain ⟨_,_,lo,_,room,_⟩ := HostPacking.measure_exact.mp measured
  rw [← words_cells]
  apply words_eq
  intro j hj
  rw [clear_keeps span (HostPath.request_exact.mp h.accepted).1 (by omega) (by omega),
    h.keeps (by omega)]

theorem WritePack.data_run (h : WritePack file l f x s y z) (seed : LinuxSeed.verify file = true)
    (ok : Admitted (ram l x) s src) (maps : DataAccess l x (ram l x)) :
    ∃ v, DataRun file l f z (ram l x) src v := by
  let m := ram l x
  obtain ⟨count,lo,hi,room,len,fit⟩ := ok.data
  let span : Span := ⟨count,m 50003 / 8⟩
  have measured : measure (m 50002) (m 50003) (m 50004) = some span :=
    HostPacking.measure_exact.mpr ⟨ok.header.2.2.1,ok.header.2.2.2,lo,hi,room,len,rfl⟩
  have packed : HostPacking.pack (m 50004) (ramWords l (clear l z m span) (m 50002) span.count) = some src := by
    rw [h.source measured]
    exact HostPacking.pack_exact.mpr ⟨ok.header.2.2.2,fit⟩
  have ready : Launch l f (clear l z m span) := (((h.path.launch.copied ..).copied ..).copied ..).copied ..
  by_cases zero : span.count = 0
  · exact ⟨⟨f,copy l (clear l z m span) 50007 [6],ready.page.read⟩,span,_,measured,packed,rfl,rfl,
      by rw [ite_eq_left zero]⟩
  obtain ⟨source,dest⟩ := maps span measured zero
  obtain ⟨w,cmd⟩ := data_command seed ready measured
    ⟨fun j hj => h.mapped source j hj,fun j hj => h.mapped dest j hj⟩ packed
  exact ⟨⟨f,copy l w 50007 [6],cmd.launch.page.read⟩,span,w,measured,packed,rfl,rfl,
    by rw [ite_eq_right zero]; exact cmd⟩

theorem WritePack.prepared (h : WritePack file l f x s y z)
    (run : DataRun file l f z (ram l x) src v) : HostPath.prepare (ram l x) = some (s,src) := by
  obtain ⟨span,_,measured,packed,_⟩ := run
  obtain ⟨head,valid⟩ := HostPath.request_exact.mp h.accepted
  obtain ⟨_,_,lo,hi,room,len,_⟩ := HostPacking.measure_exact.mp measured
  rw [h.source measured] at packed
  exact HostPath.prepare_exact.mpr ⟨head,h.write,valid,span.count,lo,hi,room,len,
    (HostPacking.pack_exact.mp packed).2⟩

/-- Neither the clear effects nor the data patch comes close to either
packed path slot or the saved `name` register's pointed-to word. -/
theorem WritePack.toDirectory (h : WritePack file l f x s y z)
    (run : DataRun file l f z (ram l x) src v) : ToDirectory l z v (name (ram l x) s) := by
  obtain ⟨span,w,_,_,frame,atDir,call⟩ := run
  obtain ⟨head,valid⟩ := HostPath.request_exact.mp h.accepted
  have keep : Keeps l z v.x 51000 10000000 := by
    intro i lo hi
    rw [atDir,copy_frame _ (.inr (by simp; omega))]
    split at call
    · rw [call]; exact clear_keeps _ head lo hi
    · rw [call.frame (.inr (by omega)) (.inl (by simp only [addr,packRequest]; omega))]
      exact clear_keeps _ head lo hi
  obtain ⟨lo,_,hi⟩ := valid.window
  rw [Parts.raw,List.length_append] at hi
  exact ⟨fun i low high => keep i low (by omega),
    keep _ (by unfold name; omega) (by unfold name; omega),
    by rw [frame]; exact h.path.launch.bank.apart (by decide)⟩

end FormLang.Stage2.LinuxPath
