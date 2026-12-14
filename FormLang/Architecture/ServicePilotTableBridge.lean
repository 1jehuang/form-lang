import FormLang.Architecture.ServicePilotTlbProject

/-! Layout bridge from the byte-addressed reused pilot memory to the
normalized word view of `BootCacheWalk`.

`ServiceReuse` stores entry `i` of table page `P` at key `P*4096 + 8*i`;
`BootCacheLive.Tables` reads it at `P*4096 + i`. `norm s raw` rewrites exactly
the 2*4*512 normalized table keys of `s` to `tableWordView raw`, and `bridge`
then restages the incoming tenant's private frames with a view `v` of `raw`.
By construction `bridge s raw t v = restaged (norm s raw) (peer t) v`.

Proved:
* `bridge_table`: table entries agree entrywise with the byte layout;
* `bridge_private`: incoming private frames equal `v` (reuse words or bytes);
* `norm_ready`: `Ready b t s` and `ByteTables b raw` give `Ready b t (norm s raw)`;
* `reuse_byteTables`: restaging and publication preserve `ByteTables`;
* `load_word`/`load_byte`/`switched_store` instances on the bridged state.

Remaining obstruction (explicit premise `ByteTables b p.d.out.m.mem`): no
theorem in the tree relates the table pages of the retired pilot memory
`p.d.out.m.mem` to the image `b`. `Pair`/`Outcome` say nothing about table
pages, and the hardware may set A/D bits there, so the premise is stated up to
`Same` (it holds for the cold image, `byteTables_image`). Caches, registers,
CR3 and CPL come from the supplied `Ready` state `s`, not from the pilot `XSt`
(which runs at CPL0 and has no `Ready` invariant). -/
namespace FormLang.Architecture.ServicePilotTableBridge
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotTlbReuse ServicePilotTlbProject

/-- Table entries in the byte layout, up to hardware A/D bits. -/
def ByteTables (b : ByteArray) (raw : Nat → Nat) : Prop :=
  ∀ t l, l < 4 → ∀ i, i < 512 →
    Same (raw ((Sys.KBootPages.root t + l)*4096 + 8*i)) (entry b (Sys.KBootPages.root t + l) i)

theorem byteTables_of_realizes {b : ByteArray} {raw : Nat → Nat}
    (h : ByteRealizes b raw) : ByteTables b raw := by
  intro t l hl i hi; rw [h t l hl i hi]; exact Same.refl _

theorem byteTables_image (b : ByteArray) : ByteTables b (byteImageMem b) :=
  byteTables_of_realizes (byteImageMem_realizes b)

/-- Normalized table keys of both tenants. -/
def TableKey (a : Nat) : Prop :=
  ((259*4096 ≤ a ∧ a < 263*4096) ∨ (269*4096 ≤ a ∧ a < 273*4096)) ∧ a % 4096 < 512

instance (a : Nat) : Decidable (TableKey a) := by unfold TableKey; infer_instance

theorem tableKey_iff (a : Nat) : TableKey a ↔
    ∃ t l i, l < 4 ∧ i < 512 ∧ a = (Sys.KBootPages.root t + l)*4096 + i := by
  constructor
  · intro ⟨h, lo⟩
    rcases h with h | h
    · exact ⟨.a, a/4096 - 259, a%4096, by omega, lo, by simp [Sys.KBootPages.root]; omega⟩
    · exact ⟨.b, a/4096 - 269, a%4096, by omega, lo, by simp [Sys.KBootPages.root]; omega⟩
  · rintro ⟨t, l, i, hl, hi, rfl⟩
    cases t <;> simp [TableKey, Sys.KBootPages.root] <;> omega

theorem win_tableKey {a : Nat} (w : Win a) : TableKey a := by
  obtain ⟨u, l, i, hl, hi, rfl⟩ := w
  exact (tableKey_iff _).2 ⟨u, 3-l, i, by omega, hi, by simp only [tbase]⟩

theorem tableKey_not_private {a : Nat} (h : TableKey a) (u : Tenant) : ¬ privateByte u a := by
  intro p; unfold TableKey at h; unfold privateByte at p
  cases u <;> simp [Sys.KBootPages.root] at p <;> omega

/-- Normalizing map: table keys read the byte-layout cell, all else from `s`. -/
def norm (s : MSt) (raw : Nat → Nat) : MSt :=
  { s with mem := fun a => if TableKey a then tableWordView raw a else s.mem a }

/-- The bridged post-restage state. -/
def bridge (s : MSt) (raw : Nat → Nat) (t : Tenant) (v : Nat → Nat) : MSt :=
  restaged (norm s raw) (peer t) v

theorem bridge_eq_restaged (s : MSt) (raw : Nat → Nat) (t : Tenant) (v : Nat → Nat) :
    bridge s raw t v = restaged (norm s raw) (peer t) v := rfl

theorem norm_interprets (s : MSt) (raw : Nat → Nat) :
    InterpretsTables raw (norm s raw).mem := by
  intro t l hl i hi
  have k : TableKey ((Sys.KBootPages.root t + l)*4096 + i) := (tableKey_iff _).2 ⟨t, l, i, hl, hi, rfl⟩
  simp only [norm, k, ite_true]
  exact tableWordView_interprets raw t l hl i hi

/-- Tables agree entrywise: normalized key `P*4096+i` holds byte cell `P*4096+8*i`. -/
theorem bridge_table (s : MSt) (raw : Nat → Nat) (t : Tenant) (v : Nat → Nat)
    (u : Tenant) (l i : Nat) (hl : l < 4) (hi : i < 512) :
    (bridge s raw t v).mem ((Sys.KBootPages.root u + l)*4096 + i) =
      raw ((Sys.KBootPages.root u + l)*4096 + 8*i) := by
  have k : TableKey ((Sys.KBootPages.root u + l)*4096 + i) := (tableKey_iff _).2 ⟨u, l, i, hl, hi, rfl⟩
  simp only [bridge, restaged, tableKey_not_private k, ite_false]
  exact norm_interprets s raw u l hl i hi

theorem bridge_private (s : MSt) (raw : Nat → Nat) (t : Tenant) (v : Nat → Nat)
    {a : Nat} (h : privateByte (peer t) a) : (bridge s raw t v).mem a = v a :=
  restaged_projects _ _ _ a h

theorem bridge_other (s : MSt) (raw : Nat → Nat) (t : Tenant) (v : Nat → Nat)
    {a : Nat} (k : ¬ TableKey a) (h : ¬ privateByte (peer t) a) :
    (bridge s raw t v).mem a = s.mem a := by
  simp [bridge, restaged, norm, h, k]

theorem norm_ready {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {raw : Nat → Nat} (bytes : ByteTables b raw) : Ready b t (norm s raw) := by
  have same : SameMem (norm s raw).mem s.mem := by
    intro a
    by_cases k : TableKey a
    · obtain ⟨u, l, i, hl, hi, rfl⟩ := (tableKey_iff a).1 k
      have e := norm_interprets s raw u l hl i hi
      rw [e]
      exact (bytes u l hl i hi).trans (h.live.tables u l hl i hi).symm
    · simp only [norm, k, ite_false]; exact Same.refl _
  exact ⟨⟨h.live.certified, tables_preserved h.live.tables same, h.live.activeRoot⟩,
    pscSound_same h.psc same rfl rfl, ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩

theorem bridge_ready {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {raw : Nat → Nat} (bytes : ByteTables b raw) (v : Nat → Nat) :
    Ready b t (bridge s raw t v) :=
  restaged_ready (norm_ready h bytes) _ _

/-- Packaged form of the last premise of `ServicePilotTlbProject.load_*`. -/
theorem bridge_witness {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {raw : Nat → Nat} (bytes : ByteTables b raw) (v : Nat → Nat) :
    ∃ s0, Ready b t s0 ∧ bridge s raw t v = restaged s0 (peer t) v ∧
      Ready b t (bridge s raw t v) ∧ Projects v (peer t) (bridge s raw t v) :=
  ⟨norm s raw, norm_ready h bytes, rfl, bridge_ready h bytes v, restaged_projects _ _ _⟩

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- Restaging and publication never touch a byte-layout table cell. -/
theorem reuse_byteTables {b : ByteArray} {x : XSt} {q : Sys.KService.Request}
    (small : q.code.length ≤ 256) (i : Bool) (h : ByteTables b x.m.mem) :
    ByteTables b (reuse x i q).m.mem := by
  intro t l hl j hj
  have tab : ¬ privateByte (jobId i) ((Sys.KBootPages.root t + l)*4096 + 8*j) := by
    unfold privateByte; cases t <;> cases (jobId i) <;> simp [Sys.KBootPages.root] <;> omega
  rw [frame x _ (fun w => tab (within_data small w).1)
    (by cases t <;> cases i <;> simp [Sys.KBootPages.root, BootPair.slot, BootPair.token] <;> omega)]
  exact h t l hl j hj

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- `load_word` on the bridged reused memory. Remaining premise: `tables`. -/
theorem load_word {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} (ok : ServiceCapstone.check img = some uart)
    (exit : Guest.Exit.check img) (p : Pair img B lsr)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (tables : ByteTables b p.d.out.m.mem)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge s (reuse p.d.out i q).m.mem t (fun a => (reuse p.d.out i q).m.mem (cell a))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q pa)) :=
  ServicePilotTlbProject.load_word ok exit p small i
    (norm_ready h (reuse_byteTables small i tables)) rs ops rd ra

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- `load_byte` on the bridged reused memory. Remaining premise: `tables`. -/
theorem load_byte {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} {p : Pair img B lsr} (post : Outcome p uart)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (tables : ByteTables b p.d.out.m.mem)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge s (reuse p.d.out i q).m.mem t (Scrub.Low.byte (reuse p.d.out i q))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
        Isa.getB (ServiceReuse.expected i q pa) (pa%8) 1)) :=
  ServicePilotTlbProject.load_byte post small i
    (norm_ready h (reuse_byteTables small i tables)) rs ops rd ra

/-- `switched_store` on any bridged state. -/
theorem switched_store {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {raw : Nat → Nat} (bytes : ByteTables b raw) (v : Nat → Nat) (rs : Nat)
    (ops : List (Nat × Nat)) (ra rv : Nat) :
    let r := bridge s raw t v
    r.reg rs = jobCR3 b (peer t) → (afterSwitch r rs ops).reg ra < KBASE →
    (∀ pa, (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) true).1 = some pa →
      privateByte (peer t) pa ∧ ¬ privateByte t pa ∧ ¬ Shared pa) ∧
    (∀ a, Off a → ¬ privateByte (peer t) a →
      (step (.st ra rv) (afterSwitch r rs ops)).1.mem a = r.mem a) :=
  fun selected low =>
    ServicePilotTlbProject.switched_store (bridge_ready h bytes v) rs selected ops ra rv low

end FormLang.Architecture.ServicePilotTableBridge
