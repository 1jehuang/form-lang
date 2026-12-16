import FormLang.Stage2.ProofInboxCursor

/-! One large-arena resolution and the host response. `wire` is the span
starting at `16777216 + 1048576`. Its length, not spare arena space, bounds
the terminator scan. A name is NOT a path until `readNext` validates it. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofImports ProofJobs

variable {obs : Observations} {path dir : Path} {r : Root} {src : Cells}
  {fs more : List File} {names : List Cells} {t : Cursor}

theorem First.snapshot (h : First obs path r src) : Snapshot true [(codes r.stem,src)] := by
  have size := h.valid.size
  have pos := List.length_pos_iff.mpr h.valid.nonempty
  refine ⟨by simp,h.fits.layout.2.2.2.2,h.fits.total,by simp [stems],?_,?_,by simp⟩
  · simp only [List.forall_mem_singleton,codes,List.length_map]
    exact ⟨pos,by omega,h.observed.valid.1,h.size⟩
  · rw [List.forall_mem_singleton]
    refine ⟨?_,h.observed.valid.2⟩
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    have nz : b ≠ 0 := by
      intro eq
      apply h.valid.clean
      rw [h.valid.raw,←eq]
      exact List.mem_append_right _ (List.mem_append_left _ hb)
    exact ⟨Nat.pos_of_ne_zero (fun eq => nz (UInt8.toNat_inj.mp eq)),Nat.le_of_lt_succ b.toNat_lt⟩

def wire (names : List Cells) : Cells := names.flatMap (· ++ [0])

private theorem wire_split (ok : ∀ n ∈ names, identifier n = true) :
    (wire names).splitOn 0 = names ++ [[]] := by
  induction names with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have clean : 0 ∉ n := fun h => absurd ((identifier_bytes head).2 _ h).1 (by decide)
    have eq : wire (n :: ns) = n ++ 0 :: wire ns := by simp [wire]
    rw [eq,List.splitOn_append_cons_self_of_not_mem clean,ih tail]; rfl

/-- Includes a possible early depth retry. Every terminated field is a
fresh identifier, but guest success here does not imply host admissibility. -/
theorem request_frame (h : run true fs = .error (.batch names)) :
    publish (run true fs) = (1,wire names) ∧ 0 < (wire names).length ∧
    (wire names).splitOn 0 = names ++ [[]] ∧ Requests fs names := by
  obtain ⟨_,ne,unique,fresh⟩ := run_batch h
  refine ⟨by rw [h]; rfl,?_,wire_split (fun n hn => (fresh n hn).1),unique,fresh⟩
  cases names with
  | nil => contradiction
  | cons => simp [wire]; omega

def requests (obs : Observations) (dir : Path) (s : Cursor) (serial : Cells) : Option Cursor :=
  if serial.length = 0 ∨ serial.length > 786432 then none else
  match (serial.splitOn 0).reverse with
  | [] :: rev => rev.reverse.foldlM (readNext obs dir) s
  | _ => none

/-- An independent description of a whole retry using files, not cursor
execution. The names are in the resolver's request order, not DFS postorder. -/
structure Batch (obs : Observations) (dir : Path) (fs more : List File) : Prop where
  requested : run true fs = .error (.batch (stems more))
  width : (wire (stems more)).length ≤ 786432
  allowed : ∀ f ∈ more, Allowed obs dir f
  fits : Fits (fs ++ more)

theorem Batch.fresh (h : Batch obs dir fs more) :
    more ≠ [] ∧ (stems more).Nodup ∧ ∀ n ∈ stems more, n ∉ stems fs := by
  obtain ⟨_,ne,unique,fresh⟩ := run_batch h.requested
  exact ⟨fun eq => ne (by rw [eq]; rfl),unique,fun n hn => (fresh n hn).2⟩

/-- Positive source sizes pay for retries, even if every source is a
comment or otherwise makes no contribution to the final sections. -/
theorem Batch.progress (h : Batch obs dir fs more) :
    (cursor (fs ++ more)).left < (cursor fs).left := by
  have pos : 0 < raw more := by
    have ne := h.fresh.1
    cases more with
    | nil => contradiction
    | cons f more =>
      have first := (h.allowed f (.head _)).observed.valid.1
      simp only [raw,List.map_cons,List.sum_cons]; omega
  have total := h.fits.total
  rw [raw_append] at total
  simp only [cursor,raw_append]; omega

/-- Locate any field within a successful batch. The serial NUL is strictly
before `last`, the pathname NUL fits the window at 200000, and the body
uses space left by *all* preceding reads, including earlier batches. -/
theorem Batch.position {before after : List File} {f : File}
    (h : Batch obs dir fs (before ++ f :: after)) :
    let serial := 16777216 + 1048576
    let payload := wire (stems (before ++ f :: after))
    let start := serial + (wire (stems before)).length
    let last := serial + payload.length
    let s := cursor (fs ++ before)
    let t := cursor (fs ++ before ++ [f])
    payload.drop (start - serial) = f.1 ++ 0 :: wire (stems after) ∧
    start + f.1.length < last ∧ last < 16777216 + 1850000 ∧
    200000 + dir.length + f.1.length + 5 < 204096 ∧
    readNext obs dir s f.1 = some t ∧ 0 < f.2.length ∧ f.2.length ≤ limit s f.1 ∧
    t.free = data s f.1 + f.2.length + 1 ∧ t.left + f.2.length = s.left := by
  have split : wire (stems (before ++ f :: after)) =
      wire (stems before) ++ (f.1 ++ 0 :: wire (stems after)) := by simp [wire,stems]
  have width := h.width
  have read := h.allowed f (List.mem_append_right before (.head _))
  have path := read.request.short
  simp only [sibling,List.length_append,List.length_map,show suffix.length = 5 from rfl] at path
  have fits : Fits (fs ++ before ++ [f]) := by
    apply Fits.prefix (more := after)
    simpa [List.append_assoc] using h.fits
  have room := fits.prefix.push_iff.mp fits
  have pos := read.observed.valid.1
  have size := read.size
  dsimp only
  refine ⟨?_,?_,by omega,by omega,(readNext_iff fits.prefix).mpr ⟨f.2,read,fits,rfl⟩,
    pos,by unfold limit; omega,?_,?_⟩
  · rw [Nat.add_sub_cancel_left,split,List.drop_left]
  · rw [split,List.length_append,List.length_append,List.length_cons]; omega
  · rw [←push_cursor]; rfl
  · rw [←push_cursor]; exact Nat.sub_add_cancel room.1

/-- Admission is preserved *before* calling the resolver again. In
particular no successful response can create a duplicate indexed stem. -/
theorem Batch.snapshot (h : Batch obs dir fs more) : Snapshot true (fs ++ more) := by
  have old := (run_batch h.requested).1
  have ids : ∀ f ∈ more, identifier f.1 = true := fun f hf => (h.allowed f hf).request.id
  refine ⟨by simp [old.nonempty],h.fits.layout.2.2.2.2,h.fits.total,?_,
    List.forall_mem_append.mpr ⟨old.sizes,?_⟩,List.forall_mem_append.mpr ⟨old.bytes,?_⟩,?_⟩
  · rw [stems,List.map_append]
    refine List.nodup_append.mpr ⟨old.unique,h.fresh.2.1,?_⟩
    rintro a ha b hb rfl
    exact h.fresh.2.2 a hb ha
  · intro f hf
    have read := h.allowed f hf
    have size := read.request.size
    exact ⟨List.length_pos_iff.mpr (identifier_bytes (ids f hf)).1,by omega,
      read.observed.valid.1,read.size⟩
  · intro f hf
    refine ⟨?_,(h.allowed f hf).observed.valid.2⟩
    intro c hc
    have := (identifier_bytes (ids f hf)).2 c hc
    omega
  · have ne := old.nonempty
    cases fs with
    | nil => contradiction
    | cons => exact List.forall_mem_append.mpr ⟨old.siblings,ids⟩

theorem requests_iff (ok : Fits fs) (h : run true fs = .error (.batch names)) :
    requests obs dir (cursor fs) (wire names) = some t ↔
      ∃ more, Batch obs dir fs more ∧ t = cursor (fs ++ more) := by
  obtain ⟨_,pos,split,_⟩ := request_frame h
  simp only [requests,split,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.reverse_reverse]
  constructor
  · intro read
    split at read <;> try contradiction
    rename_i width
    obtain ⟨extra,rfl,allowed,fits,eq⟩ := (fill_iff ok).mp read
    exact ⟨extra,⟨h,by omega,allowed,fits⟩,eq⟩
  · rintro ⟨extra,batch,rfl⟩
    have eq := batch.requested
    rw [h] at eq
    cases eq
    have width := batch.width
    rw [ite_eq_right (by omega)]
    exact (fill_iff ok).mpr ⟨extra,rfl,batch.allowed,batch.fits,rfl⟩

inductive Action where
  | done
  | retry (s : Cursor)

/-- Branch on the guest's published status and word span. All error codes
other than requests stop. No request on the sealed kind-5 path is modeled. -/
def step (obs : Observations) (dir : Path) (s : Cursor) : Option Action :=
  if s.free ≥ 2497152 then none else
  match publish (run true s.files) with
  | (0,serial) =>
    if 2 ≤ serial.length ∧ serial.length ≤ 786432 + 2 ∧ serial.getLast? = some 0 then
      some .done else none
  | (1,serial) => (requests obs dir s serial).map Action.retry
  | _ => none

private theorem step_done {imp root} (ok : Fits fs) (h : run true fs = .ok (imp,root)) :
    step obs dir (cursor fs) = some .done := by
  have guard := (resolve_frame (resolve_iff.mpr (run_iff.mp h))).2.2
  rw [step,ite_eq_right (Nat.not_le.mpr ok.room)]
  change run true (cursor fs).files = _ at h
  change 2 ≤ (publish (run true (cursor fs).files)).2.length ∧
    (publish (run true (cursor fs).files)).2.length ≤ 786432 + 2 at guard
  rw [h] at guard ⊢
  simp only [publish] at guard ⊢
  refine ite_eq_left ⟨guard.1,guard.2,?_⟩
  rw [List.getLast?_append,show 0 :: (root ++ [0]) = (0 :: root) ++ [0] from rfl,
    List.getLast?_append]; rfl

private theorem step_batch (ok : Fits fs) (h : run true fs = .error (.batch names)) :
    step obs dir (cursor fs) = (requests obs dir (cursor fs) (wire names)).map Action.retry := by
  rw [step,ite_eq_right (Nat.not_le.mpr ok.room)]
  change run true (cursor fs).files = _ at h
  rw [h]; rfl

theorem step_iff {a} (ok : Fits fs) : step obs dir (cursor fs) = some a ↔
    (a = .done ∧ ∃ imp root, Resolved true fs imp root) ∨
    ∃ more, Batch obs dir fs more ∧ a = .retry (cursor (fs ++ more)) := by
  constructor
  · intro yes
    cases h : run true fs with
    | ok pair =>
      obtain ⟨imp,root⟩ := pair
      rw [step_done ok h] at yes
      exact .inl ⟨(Option.some.inj yes).symm,imp,root,run_iff.mp h⟩
    | error stop =>
      cases stop with
      | batch names =>
        rw [step_batch ok h] at yes
        obtain ⟨t,read,rfl⟩ := Option.map_eq_some_iff.mp yes
        obtain ⟨more,batch,rfl⟩ := (requests_iff ok h).mp read
        exact .inr ⟨more,batch,rfl⟩
      | _ =>
        rw [step,ite_eq_right (Nat.not_le.mpr ok.room)] at yes
        change run true (cursor fs).files = _ at h
        rw [h] at yes
        contradiction
  · rintro (⟨rfl,imp,root,done⟩ | ⟨more,batch,rfl⟩)
    · exact step_done ok (run_iff.mpr done)
    · rw [step_batch ok batch.requested]
      exact Option.map_eq_some_iff.mpr ⟨_,(requests_iff ok batch.requested).mpr
        ⟨more,batch,rfl⟩,rfl⟩

end FormLang.Stage2.ProofInbox
