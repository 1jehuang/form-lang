import FormLang.Backend.X64ShippedAccept

/-! Shared bytes outside the two embedded job slots. Split only the zero runs
that cross slot boundaries, without expanding the templates into byte literals. -/
namespace FormLang.Architecture.ServicePlatformTemplateChunks
open FormLang.Backend.X64ShippedImage FormLang.Backend.X64ShippedAccept

private def pre := segs.take 96
private def oldA := (segs.drop 96).take 4
private def mid := (segs.drop 101).take 15
private def oldB := (segs.drop 117).take 4
private def post := segs.drop 122
private def bytes (ss : List Seg) := (ss.map Seg.bytes).flatten

def p : List UInt8 := bytes pre
def a : List UInt8 := bytes oldA ++ List.replicate 2023 0
def m : List UInt8 := List.replicate 6121 0 ++ bytes mid ++ List.replicate 4056 0
def b : List UInt8 := bytes oldB ++ List.replicate 2023 0
def q : List UInt8 := List.replicate 6121 0 ++ bytes post

private theorem bytes_length (ss : List Seg) :
    (bytes ss).length = ss.foldr (fun s n => segLen s + n) 0 := by
  unfold bytes
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
      segLen_bytes, List.foldr_cons, ih]

set_option maxRecDepth 4096 in
theorem spans : p.length = 0x8000 ∧ a.length = 2072 ∧ m.length = 38888 ∧ b.length = 2072 := by
  simp only [p, a, m, b, List.length_append, List.length_replicate, bytes_length]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem splitRun (i j : Nat) :
    (Seg.run 0 (i+j)).bytes = List.replicate i 0 ++ List.replicate j 0 := by
  rw [List.replicate_append_replicate]
  rfl

set_option maxRecDepth 4096 in
private theorem original : segs = pre ++ oldA ++ [.run 0 8144] ++ mid ++
    [.run 0 4056] ++ oldB ++ [.run 0 8144] ++ post := by rfl

theorem source : shipped.data.toList = p ++ a ++ m ++ b ++ q := by
  have run : (Seg.run 0 8144).bytes = List.replicate 2023 0 ++ List.replicate 6121 0 :=
    splitRun 2023 6121
  simp only [shipped, shippedList, List.toList_toArray, original, p, a, m, b, q, bytes,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, run, List.append_assoc]
  rfl

private def newA := Seg.lit 25 6277101735386680764176071790128604879584176795969512276009
private def newB := Seg.lit 17 680564733841876926945195958937245974529

set_option maxRecDepth 4096 in
private theorem patched : stagedSegs = pre ++ [newA, .run 0 8168] ++ mid ++
    [.run 0 4064, newB, .run 0 8168] ++ post := by rfl

theorem target : staged.data.toList = p ++
    ([41,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1] ++ List.replicate 2047 0) ++ m ++
    ([0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2] ++ List.replicate 2047 0) ++ q := by
  have run : (Seg.run 0 8168).bytes = List.replicate 2047 0 ++ List.replicate 6121 0 :=
    splitRun 2047 6121
  have lead : (Seg.run 0 4064).bytes = List.replicate 4056 0 ++ List.replicate 8 0 :=
    splitRun 4056 8
  simp only [staged, stagedList, List.toList_toArray, patched, p, m, q, bytes,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, run, lead, List.append_assoc]
  rfl

end FormLang.Architecture.ServicePlatformTemplateChunks
