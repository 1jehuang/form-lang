import FormLang.Architecture.ServicePilotXlateBridge

/-! Threaded slot reads.

`ServicePilotXlateBridge.xlate_slot` translates each of the 22 frame slots on the
freshly loaded state `live b raw t r`. Here the reads are threaded: `rd s va`
is the state after a CPL-0 read of `va` (the TLB, A-bit memory and
paging-structure-cache updates of `X86.step (.ld _ _)`, registers untouched),
and `seq b raw t r k` is `live` after reading slots `0 .. k-1` in order.

* `walkL_tables`: a hardware walk keeps `Tables` (it only sets A bits).
* `xlate_seq`: slot `k` read on `seq … k` translates to `phys b t (slot k)`.
* `tables_seq`, `cr3_seq`: every threaded state keeps `Tables` and the CR3.
* `liveTrSeq` / `restoreS` / `ready`: the restore path with POPs read at the
  threaded translations, and `ServicePilotPopXlate.ready` over it.

The 22 slots lie in one 4 KiB page (`0x10cf50 .. 0x10cff8`): the first read
misses and walks, every later read hits the filled TLB entry. -/
namespace FormLang.Architecture.ServicePilotXlateChain
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge
  ServicePilotGprRestore ServicePilotPopXlate ServicePilotXlateBridge
open BootInterrupt (regs frame)

/-- The state after a CPL-0 read of `va` (as `step (.ld _ _)`, without the
register write and data cache). -/
def rd (s : MSt) (va : Nat) : MSt :=
  let x := xlate s va false
  { s with tlb := x.2.1
           mem := x.2.2.2
           psc := fillPsc s va }

/-- Frame slot `k`. -/
def slot (k : Nat) : Nat := frame false + 8 * k

theorem slot_eq (k : Nat) : slot k = 1101648 + 8 * k := rfl

/-- `live` after reading slots `0 .. k-1` in order. -/
def seq (b : ByteArray) (raw : Nat → Nat) (t : Tenant) (r : Nat) : Nat → MSt
  | 0 => live b raw t r
  | k + 1 => rd (seq b raw t r k) (slot k)

theorem walkL_tables {b : ByteArray} (va : Nat) :
    ∀ (l bs : Nat) (w u x : Bool) {m : Nat → Nat}, Tables b m →
      Tables b (walkL va l bs w u x m).2.2
  | l, bs, w, u, x, m, h => by
    rw [walkL]
    dsimp only
    split
    · have h1 := tables_preserved h (sameMem_upd _ _ _ (same_setA (m (bs + idx va l))))
      match l with
      | 0 => exact h1
      | l + 1 =>
        dsimp only
        split
        · exact h1
        · exact walkL_tables va l _ _ _ _ h1
    · exact h

theorem slot_page (k : Nat) (hk : k < 22) : vpn (slot k) = vpn (slot 0) ∧
    slot k % 4096 = slot k - slot 0 / 4096 * 4096 := by
  simp only [slot_eq, vpn]; omega

/-- Facts about the encoded TLB value of a supervisor leaf. -/
theorem enc_facts (L : Leaf) (d : Bool) (al : L.frame % 4096 = 0) (lt : L.frame < 2^52)
    (hu : L.u = false) : fr (enc L d) = L.frame ∧ uBit (enc L d) = false := by
  simp only [fr, nextBase, uBit, X86.enc, hu, decide_eq_false_iff_not, Bool.false_eq_true,
    ite_false, Nat.add_zero]
  generalize L.pk % 16 = p
  have hw : (if L.w then 2 else 0) = 0 ∨ (if L.w then 2 else 0) = 2 := by cases L.w <;> simp
  have hd : (if d then 64 else 0) = 0 ∨ (if d then 64 else 0) = 64 := by cases d <;> simp
  have hx : (if L.nx then 2^63 else 0) = 0 ∨ (if L.nx then 2^63 else 0) = 2^63 := by
    cases L.nx <;> simp
  generalize (if L.w then 2 else 0) = w at *
  generalize (if d then 64 else 0) = e at *
  generalize (if L.nx then 2^63 else 0) = x at *
  rw [Nat.mod_eq_of_lt lt]
  constructor <;> omega

theorem live_cr3 {b : ByteArray} (pages : Sys.KBootPages.accept b) (raw : Nat → Nat) (t : Tenant)
    (r : Nat) : (live b raw t r).cr3 = Sys.KBootPages.root t * 4096 := by
  have c := pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  have job := c.2 t (by cases t <;> simp)
  have bound : Sys.KBootPages.root t * 4096 < 2^63 := by cases t <;> decide
  simp only [live, step, ServicePilotReadyDerive.supervisor, job, Nat.mod_eq_of_lt bound]

theorem live_tlb (b : ByteArray) (raw : Nat → Nat) (t : Tenant) (r q v : Nat) :
    (live b raw t r).tlb q v = none := by
  simp only [live, step, ServicePilotReadyDerive.supervisor]
  by_cases h : jobCR3 b t / 2 ^ 63 % 2 = 1 <;> simp [h, invPcid]

/-- The first slot read on `live`: a miss whose walk is `walk_lo`'s. -/
theorem first {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (t : Tenant) (r va : Nat) (lo : va < 2^21) :
    ∃ L : Leaf, ∃ d, L.frame = va / 4096 * 4096 ∧ L.u = false ∧
      xlate (live b raw t r) va false =
        (some (L.frame + va % 4096),
          (fun q v => if q = (if L.g then GTAG else pcid (live b raw t r)) ∧ v = vpn va
            then some (X86.enc L d) else (live b raw t r).tlb q v),
          (walkL va 3 (Sys.KBootPages.root t * 4096) true true false (tableWordView raw)).2.1,
          (walkL va 3 (Sys.KBootPages.root t * 4096) true true false (tableWordView raw)).2.2) := by
  have c := pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  have job := c.2 t (by cases t <;> simp)
  have tables : Tables b (tableWordView raw) :=
    ServicePilotReadyClose.supervisor_tables (t := t) bytes
  obtain ⟨L, hw, hf, hu, -⟩ := walk_lo c.1 tables t va lo
  refine ⟨L, dBit ((walkL va 3 (Sys.KBootPages.root t * 4096) true true false
    (tableWordView raw)).2.2 L.addr), hf, hu, ?_⟩
  have bound : Sys.KBootPages.root t * 4096 < 2^63 := by cases t <;> decide
  have rt : Sys.KBootPages.root t * 4096 / 4096 * 4096 = Sys.KBootPages.root t * 4096 := by
    cases t <;> rfl
  have klo : ¬ KBASE ≤ va := by unfold KBASE; simp; omega
  have hit : hitOk (live b raw t r) va false = false := by
    simp only [hitOk, look, live_tlb]
  have cr := live_cr3 pages raw t r
  unfold xlate
  simp only [klo, ite_false, hit, Bool.false_eq_true]
  unfold xmiss walkFrom X86.start
  have psc : ∀ q k key, (live b raw t r).psc q k key = none := by
    intro q k key
    simp only [live, step, ServicePilotReadyDerive.supervisor]
    by_cases h : jobCR3 b t / 2 ^ 63 % 2 = 1 <;> simp [h, pscInv]
  have hm : (live b raw t r).mem = tableWordView raw := rfl
  simp only [psc, X86.root, cr, rt, hm, hw]
  have al : allowed (live b raw t r) false L.w L.u L.pk = true := by
    simp only [allowed, hu]
    simp [live, step, ServicePilotReadyDerive.supervisor]
  simp only [al, ite_true, Bool.false_or, Bool.false_eq_true, ite_false]


section
variable {b : ByteArray} {raw : Nat → Nat} {t : Tenant} {r : Nat}

theorem seq_cr3 (k : Nat) : (seq b raw t r k).cr3 = (live b raw t r).cr3 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem seq_cpl (k : Nat) : (seq b raw t r k).cpl = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- A read of a slot on any state carrying the TLB filled by the first read
(and the live CR3 and CPL 0) hits that entry and changes neither TLB nor memory. -/
theorem hit (pages : Sys.KBootPages.accept b) (bytes : ByteTables b raw) (s : MSt)
    (htlb : s.tlb = (seq b raw t r 1).tlb) (hcr : s.cr3 = (live b raw t r).cr3)
    (hcpl : s.cpl = 0) (k : Nat) (hk : k < 22) :
    xlate s (slot k) false = (some (slot k), s.tlb, 0, s.mem) := by
  obtain ⟨L, d, hf, hu, hx⟩ := first pages bytes t r (slot 0) (slot_lo 0 (by decide))
  obtain ⟨pg, off⟩ := slot_page k hk
  have lt : L.frame < 2^52 := by rw [hf, slot_eq]; decide
  have al : L.frame % 4096 = 0 := by rw [hf]; omega
  obtain ⟨efr, eu⟩ := enc_facts L d al lt hu
  have pc : pcid s = pcid (live b raw t r) := by simp only [pcid, hcr]
  have pq : pcid (live b raw t r) < 4096 := Nat.mod_lt _ (by decide)
  have lk : look s.tlb (pcid s) (vpn (slot k)) = some (X86.enc L d) := by
    rw [htlb, pc, pg]
    simp only [seq, rd, hx, look]
    cases L.g
    · simp
    · have : pcid (live b raw t r) ≠ GTAG := by unfold GTAG; omega
      simp [this, live_tlb]
  have klo : ¬ KBASE ≤ slot k := by
    rw [slot_eq]; unfold KBASE; simp; omega
  have ok : hitOk s (slot k) false = true := by simp only [hitOk, lk]; rfl
  have alw : allowed s false (wBit (X86.enc L d)) (uBit (X86.enc L d)) (pkOf (X86.enc L d)) =
      true := by
    simp only [allowed, eu, hcpl]; simp
  rw [xlate]
  simp only [klo, ok, ↓reduceIte, lk, Option.getD_some, alw, efr]
  have : L.frame + slot k % 4096 = slot k := by rw [off, hf]; simp only [slot_eq]; omega
  rw [this]

theorem seq_succ (pages : Sys.KBootPages.accept b) (bytes : ByteTables b raw) :
    ∀ k, k < 22 → (seq b raw t r (k + 1)).tlb = (seq b raw t r 1).tlb ∧
      (seq b raw t r (k + 1)).mem = (seq b raw t r 1).mem
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    have ⟨ht, hm⟩ := seq_succ pages bytes k (by omega)
    have hx := hit pages bytes (seq b raw t r (k + 1)) ht (seq_cr3 _) (seq_cpl _) (k + 1) hk
    show (rd _ _).tlb = _ ∧ (rd _ _).mem = _
    simp only [rd, hx]
    exact ⟨ht, hm⟩

/-- Threaded reads: slot `k`, read after slots `0 .. k-1`, translates to `phys`. -/
theorem xlate_seq (pages : Sys.KBootPages.accept b) (bytes : ByteTables b raw) (k : Nat)
    (hk : k < 22) : (xlate (seq b raw t r k) (slot k) false).1 = phys b t (slot k) := by
  cases k with
  | zero => exact xlate_slot pages bytes t r 0 hk
  | succ k =>
    obtain ⟨ht, -⟩ := seq_succ (t := t) (r := r) pages bytes k (by omega)
    rw [hit pages bytes _ ht (seq_cr3 _) (seq_cpl _) (k + 1) hk]
    exact ((slot_ident pages t _ hk).1).symm

/-- Every threaded state keeps the checked page tables. -/
theorem tables_seq (pages : Sys.KBootPages.accept b) (bytes : ByteTables b raw) (k : Nat)
    (hk : k ≤ 22) : Tables b (seq b raw t r k).mem := by
  have t0 : Tables b (tableWordView raw) :=
    ServicePilotReadyClose.supervisor_tables (t := t) bytes
  have t1 : Tables b (seq b raw t r 1).mem := by
    obtain ⟨L, d, -, -, hx⟩ := first pages bytes t r (slot 0) (slot_lo 0 (by decide))
    show Tables b (rd _ _).mem
    simp only [rd, seq, hx]
    exact walkL_tables _ _ _ _ _ _ t0
  cases k with
  | zero => exact t0
  | succ k => rw [(seq_succ pages bytes k (by omega)).2]; exact t1

/-- Threaded reads keep the CR3 of `live` (the tenant root). -/
theorem cr3_seq (pages : Sys.KBootPages.accept b) (k : Nat) :
    (seq b raw t r k).cr3 = Sys.KBootPages.root t * 4096 := by
  rw [seq_cr3, live_cr3 pages]

end

/-- The threaded CPL-0 read translation for tenant `a`: slot `k = (v - frame false) / 8`
is read on `seq … k`, the state after reading slots `0 .. k-1`. -/
def seqTr (b : ByteArray) (raw : Nat → Nat) (r : Nat) (v : Nat) : Option Nat :=
  (xlate (seq b raw .a r ((v - frame false) / 8)) v false).1

theorem seqTr_slot {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r k : Nat) (hk : k < 22) :
    seqTr b raw r (frame false + 8*k) = some (frame false + 8*k) := by
  have hi : (frame false + 8*k - frame false) / 8 = k := by omega
  unfold seqTr; rw [hi]
  exact (xlate_seq pages bytes k hk).trans (slot_ident pages .a k hk).1

/-- `restorePath` with each POP slot read at its threaded translation. -/
def restoreS (b : ByteArray) (raw : Nat → Nat) (r : Nat) (k : MSt) : Option (MSt × User) :=
  (supervisorPath b raw k).map fun su =>
    ({su.1 with reg := popX raw (seqTr b raw r) (frame false) regs.reverse 0 su.1.reg}, su.2)

theorem restoreS_eq_X {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r : Nat) (k : MSt) : restoreS b raw r k = restoreX b raw k := by
  have h : ∀ f, popX raw (seqTr b raw r) (frame false) regs.reverse 0 f =
      popAt raw (frame false) regs.reverse 0 f := fun f =>
    popX_eq raw _ _ 22 (fun k hk => seqTr_slot pages bytes r k hk) _ _ _
      (by simp [regs, Backend.X64Trap.bootRegs])
  rw [restoreX_eq pages]
  simp only [restoreS, restorePath, h]

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- `ServicePilotPopXlate.ready` with the POP registers read at the threaded
translations (`seqTr`), each read seeing the TLB fills and A-bit writes of the
earlier ones. -/
theorem ready (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s u, restoreS b (build p.d.out q).m.mem r k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  rw [restoreS_eq_X (pages_of ok) (ServicePilotReadyClose.frame_tables ok run q small)]
  exact ServicePilotPopXlate.ready ok enter run q small

end FormLang.Architecture.ServicePilotXlateChain
