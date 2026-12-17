import FormLang.Stage2.ProofVectorLiveWord

/-!
# Live unit-stride RV64V transfers

Under `ProofVectorLiveMachine`'s coherent Sv39/PMP and RV64V 1.0 assumptions,
the four GP-relative words need not share a page or be contiguous in physical
memory. Resolve each lane against the current RAM and require its own backing,
including for stores. The result concerns the active lanes on normal completion,
not fault delivery, partial effects of faulting stores or hardware access order.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Reg Lane Vec Mem)
open Simd.VectorPatch (Env Machine wordIndex supplied issue unit64)
open Simd.VectorMixed (execute write)
open Boot (Input Start)

variable {file : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {m : Bytes}
variable {addr : Word} {p : Nat} {pa : Lane → Nat}

private theorem unit_index_iff : wordIndex addr = some p ↔
    addr.toNat = GP_VA + 8*p ∧ addr.toNat + 32 ≤ 2^64 := by
  unfold wordIndex GP_VA
  constructor
  · intro h
    split at h
    · have eq := Option.some.inj h
      omega
    · contradiction
  · rintro ⟨base,bound⟩
    rw [ite_eq_left (by omega), Option.some.injEq]
    omega

private theorem unit_supplied_iff : supplied (d.data m) p ↔
    ∀ k : Lane, Simd.Ram (p + k.val) ∧ d.backed (p + k.val) = true := by
  constructor
  · intro h k
    specialize h k
    unfold Input.data at h
    split at h
    · assumption
    · contradiction
  · intro h k
    rw [Input.data, ite_eq_left (h k)]
    rfl

/-- Exactly the span accepted by the projected instruction, with a separate
current translation and availability check at each virtual address. -/
theorem unit_access_iff (start : Start file d t) (image : Resident file m) :
    (addr.toNat + 32 ≤ 2^64 ∧ ∀ k : Lane, Access d t m (addr.toNat + 8*k.val) (pa k)) ↔
    ∃ p, wordIndex addr = some p ∧ supplied (d.data m) p ∧ pa = fun k => wordPA (p + k.val) := by
  constructor
  · rintro ⟨bound,lanes⟩
    obtain ⟨p,_,_,base,_⟩ := (access_iff start image).mp (lanes 0)
    change addr.toNat = GP_VA + 8*p at base
    have all : ∀ k : Lane, (Simd.Ram (p + k.val) ∧ d.backed (p + k.val) = true) ∧
        pa k = wordPA (p + k.val) := by
      intro k
      obtain ⟨q,ram,bk,va,physical⟩ := (access_iff start image).mp (lanes k)
      have eq : q = p + k.val := by omega
      subst q
      exact ⟨⟨ram,bk⟩,physical⟩
    exact ⟨p,unit_index_iff.mpr ⟨base,bound⟩,unit_supplied_iff.mpr fun k => (all k).1,
      funext fun k => (all k).2⟩
  · rintro ⟨p,idx,ok,rfl⟩
    obtain ⟨base,bound⟩ := unit_index_iff.mp idx
    refine ⟨bound,fun k => (access_iff start image).mpr ?_⟩
    obtain ⟨ram,bk⟩ := unit_supplied_iff.mp ok k
    exact ⟨p + k.val,ram,bk,by omega,rfl⟩

/-- Every byte of an accepted span resolves through the current Sv39 tables,
not just the first byte of each doubleword. -/
theorem unit_bytes (start : Start file d t) (image : Resident file m)
    (idx : wordIndex addr = some p) (ok : supplied (d.data m) p) :
    ∀ k : Lane, ∀ b < 8, NativeLive.walk (t.csr CSR_SATP) m
      (addr.toNat + 8*k.val + b) = some (wordPA (p + k.val) + b) := by
  obtain ⟨_,lanes⟩ := (unit_access_iff (addr := addr)
    (pa := fun k => wordPA (p + k.val)) start image).mpr ⟨p,idx,ok,rfl⟩
  exact fun k => (lanes k).bytes start image

/-- No byte in any translated lane aliases a byte in another lane, even
if their page sizes differ. -/
theorem unit_byte_injective (start : Start file d t) (image : Resident file m)
    {base : Nat} (lanes : ∀ k : Lane, Access d t m (base + 8*k.val) (pa k))
    {k l : Lane} {x y : Nat} (hx : x < 8) (hy : y < 8)
    (eq : pa k + x = pa l + y) : k = l ∧ x = y := by
  obtain ⟨a,_,_,va,ua⟩ := (access_iff start image).mp (lanes k)
  obtain ⟨b,_,_,vb,ub⟩ := (access_iff start image).mp (lanes l)
  rw [ua,ub] at eq
  obtain ⟨ab,xy⟩ := NativeMapping.wordPA_byte_injective hx hy eq
  exact ⟨Fin.ext (by omega),xy⟩

private theorem unit_load (ok : supplied (d.data m) p) :
    (fun k : Lane => (d.data m (p + k.val)).getD 0) =
      fun k => BitVec.ofNat 64 (readLE m (wordPA (p + k.val)) 8) := by
  funext k
  rw [Input.data,ite_eq_left (unit_supplied_iff.mp ok k)]
  rfl

private theorem unit_writes (m : Mem) (p : Nat) (v : Vec) :
    write (write (write (write m p (v 0)) (p+1) (v 1)) (p+2) (v 2)) (p+3) (v 3) =
      fun q => if h : p ≤ q ∧ q < p+4 then some (v ⟨q-p, by omega⟩) else m q := by
  funext q
  by_cases inside : p ≤ q ∧ q < p+4
  · rw [dite_eq_left inside]
    have atLane : q = p ∨ q = p+1 ∨ q = p+2 ∨ q = p+3 := by omega
    rcases atLane with rfl | rfl | rfl | rfl <;> simp [write]
  · rw [dite_eq_right inside]
    simp only [write, ite_eq_right (show q ≠ p+3 by omega), ite_eq_right (show q ≠ p+2 by omega),
      ite_eq_right (show q ≠ p+1 by omega), ite_eq_right (show q ≠ p by omega)]

/-- The four eight-byte stores update exactly the specified words and frame
all other words, including unavailable ones. -/
theorem data_write4 (ok : supplied (d.data m) p) (v : Vec) :
    d.data (write4 m (fun k => wordPA (p + k.val)) v) =
      fun q => if h : p ≤ q ∧ q < p+4 then some (v ⟨q-p, by omega⟩) else d.data m q := by
  have lane := unit_supplied_iff.mp ok
  rw [write4, data_store d _ (v 3) (lane 3).1 (lane 3).2,
    data_store d _ (v 2) (lane 2).1 (lane 2).2, data_store d _ (v 1) (lane 1).1 (lane 1).2,
    data_store d _ (v 0) (lane 0).1 (lane 0).2]
  exact unit_writes _ p v

/-- Each lane preserves the code and page tables needed by subsequent steps. -/
theorem write4_resident (image : Resident file m) (fit : Fits file)
    (ok : supplied (d.data m) p) (v : Vec) :
    Resident file (write4 m (fun k => wordPA (p + k.val)) v) := by
  have lane := unit_supplied_iff.mp ok
  have s0 := store_resident image fit (lane 0).1 (v 0).toNat
  have s1 := store_resident s0 fit (lane 1).1 (v 1).toNat
  have s2 := store_resident s1 fit (lane 2).1 (v 2).toNat
  exact store_resident s2 fit (lane 3).1 (v 3).toNat

variable {e : Env} {i j : Nat} {c u : CPU} {v : Machine} {st : Bool} {r : Reg} {a : Nat}

/-- Successful live vector accesses have exactly the mixed register and
memory effect, preserving the whole resident image for the next fetch. -/
theorem unit_project (start : Start file d t) (image : Resident file c.ram)
    (step : Exec d t e (.unit64 st r a) i c j u) :
    execute e i (c.project d) (.unit64 st r a) = some (j,u.project d) ∧ Resident file u.ram := by
  change j = i+1 ∧ Unit d t st r a c u at step
  obtain ⟨rfl,ready,bound,pa,lanes,rfl⟩ := step
  obtain ⟨p,idx,ok,rfl⟩ := (unit_access_iff (addr := c.rd a) (pa := pa) start image).mp
    ⟨bound,lanes⟩
  constructor
  · rw [execute,issue,ite_eq_left (show (c.project d).cfg.ready from ready),unit64,
      show wordIndex ((c.project d).rd a) = some p from idx]
    simp only [Option.bind_eq_bind,Option.bind_some,CPU.project,CPU.machine,ok,ite_true]
    cases st
    · rw [unit_load ok]
      rfl
    · simp only [ite_true,data_write4 ok]
      rfl
  · cases st
    · exact image
    · exact write4_resident image start.fits ok _

private theorem unit_enabled (step : execute e i (c.project d) (.unit64 st r a) = some (j,v)) :
    c.cfg.ready ∧ ∃ p, wordIndex (c.rd a) = some p ∧ supplied (d.data c.ram) p := by
  rw [execute,issue] at step
  by_cases ready : (c.project d).cfg.ready
  · rw [ite_eq_left ready,unit64] at step
    cases idx : wordIndex ((c.project d).rd a) with
    | none => rw [idx] at step; contradiction
    | some p =>
      by_cases ok : supplied (c.project d).vec.mem p
      · exact ⟨ready,p,idx,ok⟩
      · simp only [idx,Option.bind_eq_bind,Option.bind_some,ok,ite_false] at step
        contradiction
  · rw [ite_eq_right ready] at step
    contradiction

/-- Reconstruct a live instruction from any successful mixed unit transfer,
without assuming bounds, availability or a source-side guard. -/
theorem unit_lift (start : Start file d t) (image : Resident file c.ram)
    (step : execute e i (c.project d) (.unit64 st r a) = some (j,v)) :
    ∃ u, Exec d t e (.unit64 st r a) i c j u ∧ u.project d = v := by
  obtain ⟨ready,p,idx,ok⟩ := unit_enabled step
  obtain ⟨bound,lanes⟩ := (unit_access_iff (addr := c.rd a)
    (pa := fun k => wordPA (p + k.val)) start image).mpr ⟨p,idx,ok,rfl⟩
  have live : ∃ u, Exec d t e (.unit64 st r a) i c (i+1) u :=
    ⟨_,rfl,ready,bound,_,lanes,rfl⟩
  obtain ⟨u,h⟩ := live
  have eq := (unit_project start image h).1
  rw [step] at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨u,h,rfl⟩

/-- Missing backing in even one lane rules out both normal steps, for
stores as well as loads. No claim about the resulting trap is needed. -/
theorem unit_unbacked (start : Start file d t) (image : Resident file c.ram) {k : Lane}
    (missing : d.backed (((c.rd a).toNat + 8*k.val - GP_VA) / 8) = false) :
    (∀ j u, ¬ Exec d t e (.unit64 st r a) i c j u) ∧
      execute e i (c.project d) (.unit64 st r a) = none := by
  have reject : ∀ j u, ¬ Exec d t e (.unit64 st r a) i c j u := by
    intro j u step
    change j = i+1 ∧ Unit d t st r a c u at step
    obtain ⟨_,_,_,_,lanes,_⟩ := step
    exact Bool.false_ne_true (missing.symm.trans (lanes k).2)
  refine ⟨reject,?_⟩
  cases step : execute e i (c.project d) (.unit64 st r a) with
  | none => rfl
  | some result =>
    obtain ⟨j,v⟩ := result
    obtain ⟨u,h,_⟩ := unit_lift start image step
    exact (reject j u h).elim

end FormLang.Stage2.ProofVector.Live
