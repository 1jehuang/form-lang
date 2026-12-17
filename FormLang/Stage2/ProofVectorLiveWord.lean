import FormLang.Stage2.ProofVectorLiveMachine

/-!
# Backed words in the live mixed machine

The walk reads the current byte RAM. Residency keeps the installed tables
available, but says nothing about backing or the contents of data words.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun

variable {file : Artifact.Bytes} {d : Boot.Input} {t : NativeBootStub.State}
  {m : Bytes} {va pa a : Nat}

/-- A successful live probe names exactly a backed, non-UART RAM word. -/
theorem access_iff (start : Boot.Start file d t) (image : Resident file m) :
    Access d t m va pa ↔ ∃ a, Simd.Ram a ∧ d.backed a = true ∧
      va = GP_VA + 8*a ∧ pa = wordPA a := by
  constructor
  · rintro ⟨probe,bk⟩
    have phys := (NativeLive.access_iff image start.tablesRead start.ready).mp probe
    have first : NativeMapping.translate va = some pa := phys.2.2.2.2 0 (by decide)
    have range := NativeLive.translate_range first
    have addr : va = GP_VA + 8*((va-GP_VA)/8) := by
      have align := probe.1
      unfold GP_VA at range ⊢
      omega
    have ram : Simd.Ram ((va-GP_VA)/8) := by
      have guard := probe.2.1
      unfold Simd.Ram
      omega
    rw [addr] at phys
    exact ⟨_,ram,bk,addr,phys.unique (mapped_access ram)⟩
  · rintro ⟨a,ram,bk,rfl,rfl⟩
    refine ⟨(NativeLive.access_iff image start.tablesRead start.ready).mpr (mapped_access ram),?_⟩
    rwa [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

/-- No additional per-byte translation hypothesis is needed. -/
theorem Access.bytes (h : Access d t m va pa) (start : Boot.Start file d t)
    (image : Resident file m) :
    ∀ b < 8, NativeLive.walk (t.csr CSR_SATP) m (va+b) = some (pa+b) :=
  h.1.bytes image start.tablesRead start.ready

/-- Storing a backed word changes exactly that word in the mixed projection. -/
theorem data_store (d : Boot.Input) (m : Bytes) (v : Simd.Word) (ram : Simd.Ram a)
    (bk : d.backed a = true) :
    d.data (store m (wordPA a) v.toNat) = Simd.VectorMixed.write (d.data m) a v := by
  -- Construct the scalar correspondence witness from the current byte RAM
  -- solely to apply the little-endian store theorem.
  let s : RSt := ⟨fun _ => 0, fun x => ramCells m ((x-GP_VA)/8)⟩
  have rel : Corresponds m s := by
    intro i _
    change ramCells m i = ramCells m ((GP_VA + 8*i - GP_VA)/8)
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  have cell {q : Nat} (hq : Simd.Ram q) :
      ramCells (store m (wordPA a) v.toNat) q = if q = a then v.toNat else ramCells m q := by
    refine (store_preserves (a := a) rel v.isLt q hq).trans ?_
    change (if GP_VA + 8*q = GP_VA + 8*a then v.toNat else s.mem (GP_VA + 8*q)) = _
    simp only [show GP_VA + 8*q = GP_VA + 8*a ↔ q = a by omega,
      show s.mem (GP_VA + 8*q) = ramCells m q from (rel q hq).symm]
  funext q
  unfold Simd.VectorMixed.write Boot.Input.data
  by_cases eq : q = a
  · subst q
    rw [ite_eq_left ⟨ram,bk⟩,ite_eq_left rfl,cell ram,ite_eq_left rfl,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [ite_eq_right eq]
    split
    · rename_i ok
      rw [cell ok.1,ite_eq_right eq]
    · rfl

/-- The entire resident segment, including code and page tables, lies below
every mapped data store, independently of the value written. -/
theorem store_resident (image : Resident file m) (fit : Fits file) (ram : Simd.Ram a) (v : Nat) :
    Resident file (store m (wordPA a) v) := by
  intro i x get
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  have lo := (NativeMapping.wordPA_bounds ram).1
  have : DIGITS ≤ DATA_PA := by decide
  unfold Fits at fit
  exact (store_frame (.inl (by omega))).trans (image i x get)

end FormLang.Stage2.ProofVector.Live
