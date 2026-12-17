import FormLang.Stage2.ProofImportsWalk

/-! Snapshot guards and output-space accounting. The raw budget counts
*every* file, even those never visited. There is no output-length guard
in `imports.form`: the bound follows from the DFS and the line grammar. -/
namespace FormLang.Stage2.ProofImports
open ProofJobs

def capacity (large : Bool) := if large then 2097152 else 393216

def raw (files : List File) := (files.map fun f => f.2.length).sum

def frame (files : List File) :=
  files.flatMap (fun f => f.1 ++ [0] ++ f.2 ++ [0]) ++ [0]

def words (files : List File) :=
  (files.map fun f => f.1.length + f.2.length + 2).sum + 1

theorem frame_length (files : List File) : (frame files).length = words files := by
  unfold frame words
  induction files with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      List.length_cons,List.length_nil] at *
    omega

/-- A guard on the complete root-first snapshot. Only the root may have
an arbitrary stem. The host's 250-byte limit on *new* `.form` requests
is not the resolver's 255-byte indexed-stem limit. -/
structure Snapshot (large : Bool) (files : List File) : Prop where
  nonempty : files ≠ []
  span : (frame files).length ≤ capacity large
  total : raw files ≤ budget large
  unique : (stems files).Nodup
  sizes : ∀ f ∈ files, 0 < f.1.length ∧ f.1.length ≤ 255 ∧
    0 < f.2.length ∧ f.2.length ≤ 131072
  bytes : ∀ f ∈ files, Bytes f.1 ∧ Bytes f.2
  siblings : ∀ f ∈ files.tail, identifier f.1 = true

def check (large : Bool) (files : List File) : Bool :=
  decide (files ≠ [] ∧ words files ≤ capacity large ∧ raw files ≤ budget large ∧
    (stems files).Nodup) &&
  files.all (fun f => decide (0 < f.1.length ∧ f.1.length ≤ 255 ∧
    0 < f.2.length ∧ f.2.length ≤ 131072)) &&
  files.all (fun f => f.1.all (fun c => decide (1 ≤ c ∧ c ≤ 255)) &&
    f.2.all (fun c => decide (1 ≤ c ∧ c ≤ 255))) &&
  files.tail.all (fun f => identifier f.1)

theorem check_iff {large files} : check large files = true ↔ Snapshot large files := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,←frame_length]
  constructor
  · rintro ⟨⟨⟨⟨ne,span,total,uniq⟩,sizes⟩,bytes⟩,siblings⟩
    exact ⟨ne,span,total,uniq,sizes,bytes,siblings⟩
  · intro ok
    exact ⟨⟨⟨⟨ok.nonempty,ok.span,ok.total,ok.unique⟩,ok.sizes⟩,ok.bytes⟩,ok.siblings⟩

theorem Bytes.no_nul {xs} (ok : Bytes xs) : 0 ∉ xs := fun h => Nat.not_succ_le_zero 0 (ok 0 h).1

/-- Splitting the word image recovers every input field in order. The last
two empty fields account for the last source terminator and the sentinel. -/
theorem split_frame {files : List File} (ok : ∀ f ∈ files, Bytes f.1 ∧ Bytes f.2) :
    (frame files).splitOn 0 = files.flatMap (fun f => [f.1,f.2]) ++ [[],[]] := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨⟨name,src⟩,tail⟩ := List.forall_mem_cons.mp ok
    have eq : frame (f :: fs) = f.1 ++ 0 :: (f.2 ++ 0 :: frame fs) := by
      simp [frame]
    rw [eq,List.splitOn_append_cons_self_of_not_mem name.no_nul,
      List.splitOn_append_cons_self_of_not_mem src.no_nul, ih tail]
    rfl

theorem Snapshot.frame_injective {large other files more} (ok : Snapshot large files)
    (ok' : Snapshot other more) (same : frame files = frame more) : files = more := by
  have h := split_frame ok.bytes
  rw [same,split_frame ok'.bytes] at h
  have eq := List.append_cancel_right h
  clear ok ok' same h
  induction files generalizing more with
  | nil => cases more <;> simp_all
  | cons f fs ih =>
    cases more with
    | nil => contradiction
    | cons g gs =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at eq
      rw [show f = g from Prod.ext eq.1.symm eq.2.1.symm, ih eq.2.2]

/-- The DFS stack stores newest first. Empty sections contribute neither
lines nor separators. No trailing NUL is included here. -/
def emit (post : List File) :=
  [10].intercalate ((post.reverse.map fun f => (parse f.2).body).filter (!·.isEmpty))

private def charge (fs : List File) := (fs.map fun f => (parse f.2).body.length + 1).sum

-- Charge one separator per file but spend at most one *between* successive
-- nonempty files. Save the remaining cell to join imports with local terms.
private theorem emit_aux {fs : List File} (bytes : ∀ f ∈ fs, Bytes f.2) :
    let out := [10].intercalate ((fs.map fun f => (parse f.2).body).filter (!·.isEmpty))
    out.length + (if fs = [] then 0 else 1) ≤ charge fs ∧ Bytes out := by
  induction fs with
  | nil => simp [charge, Bytes]
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bytes
    have good := (parse_clean head).1
    have rest := ih tail
    simp only [charge,List.map_cons,List.filter_cons,List.sum_cons,List.cons_ne_nil,ite_false] at rest ⊢
    split
    · generalize eq : (List.map (fun g : File => (parse g.2).body) fs).filter (!·.isEmpty) = ls at rest ⊢
      cases ls with
      | nil => rw [List.intercalate_singleton]; exact ⟨by omega,good⟩
      | cons d ds =>
        have ne : fs ≠ [] := by rintro rfl; contradiction
        rw [ite_eq_right ne] at rest
        rw [List.intercalate_cons_cons]
        refine ⟨?_,List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
          ⟨good,by simp⟩,rest.2⟩⟩
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
    · exact ⟨by omega,rest.2⟩

private theorem emit_bounds {fs : List File} (bytes : ∀ f ∈ fs, Bytes f.2) :
    (emit fs).length + (if fs = [] then 0 else 1) ≤ charge fs ∧ Bytes (emit fs) := by
  have h := emit_aux (fs := fs.reverse) (by simpa using bytes)
  simpa only [emit,charge,List.map_reverse,List.sum_reverse,List.reverse_eq_nil_iff] using h

-- Subtraction-free accounting so the potential also works for a nonempty
-- initial stack. Each fresh visit can spend the slot of its incoming edge.
private theorem Walk.cost {files path prev refs post} (w : Walk files path prev refs post) :
    charge post + raw prev ≤ raw post + charge prev + refs.length := by
  induction w with
  | nil => simp [Nat.add_comm]
  | skip _ _ _ ih => rw [List.length_cons]; omega
  | @add path prev name refs src mid post _ _ _ _ _ _ _ child rest =>
    have bound := parse_bounds src
    simp only [raw,charge,List.map_cons,List.sum_cons,List.length_cons] at child rest ⊢
    omega

private theorem raw_subset {fs files : List File} (uniq : (stems fs).Nodup)
    (sub : fs ⊆ files) : raw fs ≤ raw files := by
  induction fs generalizing files with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp uniq
    obtain ⟨member,subset⟩ := List.cons_subset.mp sub
    have tail : fs ⊆ files.erase f := by
      intro g hg
      have ne : g ≠ f := by
        rintro rfl
        exact fresh (List.mem_map.mpr ⟨_,hg,rfl⟩)
      exact (List.mem_erase_of_ne ne).mpr (subset hg)
    have perm := ((List.perm_cons_erase member).map (fun a => a.2.length)).sum_nat
    have bound := ih rest tail
    simp only [raw,List.map_cons,List.sum_cons] at perm bound ⊢
    omega

/-- The resulting sections fit in the *actual* raw span. In particular
neither padding up to the snapshot capacity nor unused files are needed
as a source of LF separators. -/
theorem Walk.charged {large f fs post} (ok : Snapshot large (f :: fs))
    (w : Walk (f :: fs) [f.1] [] (parse f.2).refs post) :
    (emit post).length + (parse f.2).body.length + (if post = [] then 0 else 1) ≤ raw (f :: fs) ∧
    Bytes (emit post) ∧ Bytes (parse f.2).body := by
  obtain ⟨order,disjoint,_,_⟩ := w.ordered trivial (by simp [stems])
  obtain ⟨sub,uniq⟩ := order.members
  have distinct : (stems (f :: post)).Nodup :=
    List.nodup_cons.mpr ⟨disjoint _ (.head _),uniq⟩
  have total := raw_subset distinct (List.cons_subset.mpr ⟨.head _,sub⟩)
  obtain ⟨space,valid⟩ := emit_bounds (fun g h => (ok.bytes g (sub h)).2)
  have root := (parse_clean (ok.bytes f (.head _)).2).1
  refine ⟨?_,valid,root⟩
  have len := parse_bounds f.2
  have cost := w.cost
  change charge post + 0 ≤ raw post + 0 + (parse f.2).refs.length at cost
  change f.2.length + raw post ≤ raw (f :: fs) at total
  omega

theorem Walk.bounds {large f fs post} (ok : Snapshot large (f :: fs))
    (w : Walk (f :: fs) [f.1] [] (parse f.2).refs post) :
    (emit post).length + (parse f.2).body.length ≤ raw (f :: fs) ∧
    Bytes (emit post) ∧ Bytes (parse f.2).body := by
  obtain ⟨cap,bytes⟩ := w.charged ok
  exact ⟨by omega,bytes⟩

end FormLang.Stage2.ProofImports
