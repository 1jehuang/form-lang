import FormLang.Stage2.ProofInboxRead

/-! Host snapshot cursor for `bootstrap/compile.form`. `image` represents the
words actually written in [400000,free), *without* a third terminator. The
extra zero seen by `imports.form` comes from device 1's cleared arena. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofImports ProofJobs

structure Cursor where
  files : List File
  image : Cells
  free : Nat
  left : Nat

def records (fs : List File) := fs.flatMap (fun f => f.1 ++ [0] ++ f.2 ++ [0])

/-- Closed form after copying whole files. -/
def cursor (fs : List File) : Cursor :=
  ⟨fs,records fs,400000 + (records fs).length,786432 - raw fs⟩

/-- Body destination after copying the name and its terminator. -/
def data (s : Cursor) (name : Cells) := s.free + name.length + 1

/-- Reserve one terminator for this source and a second one for the frame. -/
def limit (s : Cursor) (name : Cells) := min (min (2497152 - 2 - data s name) s.left) 131072

def push (s : Cursor) (f : File) : Cursor :=
  ⟨s.files ++ [f],s.image ++ f.1 ++ [0] ++ f.2 ++ [0],
    data s f.1 + f.2.length + 1,s.left - f.2.length⟩

structure Fits (fs : List File) : Prop where
  total : raw fs ≤ 786432
  room : (cursor fs).free < 2497152

variable {fs more : List File} {name src : Cells} {f : File}

theorem raw_append (fs more : List File) : raw (fs ++ more) = raw fs + raw more := by
  simp [raw,List.sum_append]

theorem push_cursor (fs : List File) (f : File) : push (cursor fs) f = cursor (fs ++ [f]) := by
  simp only [push,data,cursor,records,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append,List.length_cons,List.length_nil,raw_append]
  simp [raw,Nat.add_assoc,Nat.sub_sub]

theorem Fits.prefix (ok : Fits (fs ++ more)) : Fits fs := by
  obtain ⟨total,room⟩ := ok
  rw [raw_append] at total
  simp only [cursor,records,List.flatMap_append,List.length_append] at room
  exact ⟨by omega,by simp only [cursor,records]; omega⟩

theorem Fits.push_iff (ok : Fits fs) : Fits (fs ++ [f]) ↔
    f.2.length ≤ (cursor fs).left ∧ data (cursor fs) f.1 + f.2.length + 1 < 2497152 := by
  have total : raw (fs ++ [f]) ≤ 786432 ↔ f.2.length ≤ (cursor fs).left := by
    have := ok.total
    rw [raw_append, show raw [f] = f.2.length by simp [raw]]
    simp only [cursor]; omega
  rw [←total,←show (cursor (fs ++ [f])).free = data (cursor fs) f.1 + f.2.length + 1 by
    rw [←push_cursor]; rfl]
  exact ⟨fun h => ⟨h.total,h.room⟩,fun h => ⟨h.1,h.2⟩⟩

/-- The host's `[400000,free)` copy goes to guest offset 2700000. Even the
untouched zero after the copy lies inside the selected large arena. -/
theorem Fits.layout (ok : Fits fs) :
    let s := cursor fs
    s.left + raw fs = 786432 ∧ s.free = 400000 + s.image.length ∧
    16777216 + 2700000 + (s.free - 400000) < 16777216 + 4797152 ∧
    s.image.take (s.free - 400000) ++ [0] = frame fs ∧ (frame fs).length ≤ capacity true := by
  obtain ⟨total,room⟩ := ok
  simp only [cursor,Nat.add_sub_cancel_left,List.take_length,show frame fs = records fs ++ [0] by rfl,
    List.length_append,List.length_cons,List.length_nil,show capacity true = 2097152 by rfl] at *
  exact ⟨by omega,trivial,by omega,trivial,by omega⟩

variable {obs : Observations} {path dir : Path} {r : Root} {t : Cursor}

/-- Root body is read into the fixed 3500000 buffer before the two copies. -/
def readRoot (obs : Observations) (path : Path) : Option (Path × Cursor) := do
  let r ← rootName path
  let src ← source obs path 3500000 131072
  some (r.dir,push (cursor []) (codes r.stem,src))

structure First (obs : Observations) (path : Path) (r : Root) (src : Cells) : Prop where
  valid : r.Valid path
  observed : Observed obs path src
  size : src.length ≤ 131072

theorem First.fits (h : First obs path r src) : Fits [(codes r.stem,src)] := by
  have empty : Fits [] := ⟨by decide,by decide⟩
  apply (empty.push_iff (f := (codes r.stem,src))).mpr
  have len := h.valid.size
  have size := h.size
  change src.length ≤ 786432 ∧ 400000 + (codes r.stem).length + 1 + src.length + 1 < 2497152
  rw [codes,List.length_map]; omega

theorem readRoot_iff : readRoot obs path = some (dir,t) ↔
    ∃ r src, First obs path r src ∧ dir = r.dir ∧ t = cursor [(codes r.stem,src)] := by
  simp only [readRoot,Option.bind_eq_bind,Option.bind_eq_some_iff,rootName_iff,
    source_iff (data := 3500000) (limit := 131072) (by decide) (by decide) (by decide) (by decide),
    Option.some.injEq,Prod.mk.injEq,push_cursor,List.nil_append]
  exact ⟨fun ⟨r,h,src,⟨read,size⟩,d,c⟩ => ⟨r,src,⟨h,read,size⟩,d.symm,c.symm⟩,
    fun ⟨r,src,ok,d,c⟩ => ⟨r,ok.valid,src,⟨ok.observed,ok.size⟩,d.symm,c.symm⟩⟩

/-- Equivalent to the per-letter address checks on a nonempty identifier.
The final two guards are after the stem's NUL and before the read. -/
def guards (dir : Path) (s : Cursor) (name : Cells) : Bool :=
  identifier name && decide (name.length ≤ 250 ∧ s.free + name.length ≤ 2497152 - 2 ∧
    s.left ≠ 0 ∧ data s name < 2497152 - 1 ∧ (sibling dir name).length < 4096)

theorem guards_iff {s} : guards dir s name = true ↔ Request dir name ∧
    (∀ i < name.length, i < 250 ∧ s.free + i < 2497152 - 2) ∧
    s.left ≠ 0 ∧ data s name < 2497152 - 1 := by
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨id,size,room,left,body,short⟩
    exact ⟨⟨id,size,short⟩,fun _ _ => by omega,left,body⟩
  · rintro ⟨req,copy,left,body⟩
    have := List.length_pos_iff.mpr (identifier_bytes req.id).1
    have last := copy (name.length-1) (by omega)
    exact ⟨req.id,req.size,by omega,left,body,req.short⟩

/-- The mode-2 call uses path pointer 200000, `data` as `[50002]`, `limit`
as `[50003]` and width 1. A failed read never extends the returned snapshot. -/
def readNext (obs : Observations) (dir : Path) (s : Cursor) (name : Cells) : Option Cursor := do
  if !guards dir s name then none else
  let src ← source obs (sibling dir name) (data s name) (limit s name)
  some (push s (name,src))

structure Allowed (obs : Observations) (dir : Path) (f : File) : Prop where
  request : Request dir f.1
  observed : Observed obs (sibling dir f.1) f.2
  size : f.2.length ≤ 131072

private theorem read_window (g : guards dir (cursor fs) name = true) :
    let s := cursor fs
    source obs (sibling dir name) (data s name) (limit s name) = some src ↔
    Observed obs (sibling dir name) src ∧ src.length ≤ limit s name := by
  have high := (guards_iff.mp g).2.2.2
  have low : 100000 ≤ data (cursor fs) name := by simp only [data,cursor]; omega
  apply source_iff low (by omega) <;> unfold limit <;> omega

/-- The three independent restrictions on the new body (individual,
aggregate, framed) are necessary and sufficient. No subtraction can wrap. -/
theorem readNext_iff (ok : Fits fs) : readNext obs dir (cursor fs) name = some t ↔
    ∃ src, Allowed obs dir (name,src) ∧ Fits (fs ++ [(name,src)]) ∧
      t = cursor (fs ++ [(name,src)]) := by
  unfold readNext
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i pass
    have g : guards dir (cursor fs) name = true := by simpa using pass
    obtain ⟨src,read,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨observed,bound⟩ := (read_window g).mp read
    have pos := observed.valid.1
    unfold limit at bound
    rw [push_cursor] at eq
    refine ⟨src,⟨(guards_iff.mp g).1,observed,by dsimp; omega⟩,ok.push_iff.mpr ?_,
      (Option.some.inj eq).symm⟩
    dsimp only; omega
  · rintro ⟨src,accepted,fits,rfl⟩
    obtain ⟨req,observed,size⟩ := accepted
    obtain ⟨left,space⟩ := ok.push_iff.mp fits
    have pos := observed.valid.1
    dsimp only at left space pos size req
    have g : guards dir (cursor fs) name = true := by
      have := req.size
      apply guards_iff.mpr
      unfold data at *
      exact ⟨req,fun i hi => by omega,by omega,by omega⟩
    have read := (read_window (obs := obs) (src := src) g).mpr ⟨observed,by unfold limit; omega⟩
    simp [g,read,push_cursor]

/-- All names in a single request frame in order, without a resolver retry
between names. Later reads use the updated `free` and `left`. -/
theorem fill_iff {names : List Cells} (ok : Fits fs) :
    names.foldlM (readNext obs dir) (cursor fs) = some t ↔
    ∃ more, stems more = names ∧ (∀ f ∈ more, Allowed obs dir f) ∧
      Fits (fs ++ more) ∧ t = cursor (fs ++ more) := by
  induction names generalizing fs with
  | nil =>
    constructor
    · intro eq
      refine ⟨[],rfl,by simp,by simpa using ok,?_⟩
      rw [List.append_nil]; exact (Option.some.inj eq).symm
    · rintro ⟨more,h,_,_,rfl⟩
      cases more with
      | nil => rw [List.append_nil]; rfl
      | cons => contradiction
  | cons n ns ih =>
    rw [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨s,first,tail⟩
      obtain ⟨src,allowed,fit,rfl⟩ := (readNext_iff ok).mp first
      obtain ⟨more,names,rest,full,eq⟩ := (ih fit).mp tail
      rw [List.append_assoc,List.singleton_append] at full eq
      exact ⟨(n,src) :: more,congrArg (n :: ·) names,List.forall_mem_cons.mpr ⟨allowed,rest⟩,full,eq⟩
    · rintro ⟨more,names,allowed,fit,rfl⟩
      cases more with
      | nil => contradiction
      | cons f more =>
        obtain ⟨a,src⟩ := f
        obtain ⟨rfl,rest⟩ := List.cons.inj names
        obtain ⟨first,later⟩ := List.forall_mem_cons.mp allowed
        rw [←List.singleton_append,←List.append_assoc] at fit
        exact ⟨_,(readNext_iff ok).mpr ⟨src,first,fit.prefix,rfl⟩,
          (ih fit.prefix).mpr ⟨more,rest,later,fit,by rw [List.append_assoc,List.singleton_append]⟩⟩

end FormLang.Stage2.ProofInbox
