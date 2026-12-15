import FormLang.Architecture.BootResumeMemory
import FormLang.Architecture.ServicePilotFetchResidue
import FormLang.Architecture.ServicePilotTrapLink
import FormLang.Backend.X64GuestShim
import FormLang.Backend.X64GuestWrapperLow

/-! Tenant A's cold entry to the guest wrapper.

`prime` models one permitted data read translation before CALL, not a retired
instruction or a guarantee that hardware prefetches. It keeps the walk's A-bit
writes and TLB fill, leaving the PSC cold. `post` then uses the actual shim
PUSH, including the stack walk, dirty update, store and register restoration.
Both translations use the current PCID. No cached mapping is a premise. -/
namespace FormLang.Architecture.ServicePilotCallWarm
open Backend.X64 X86
open BootCacheWalk (Ready)
open BootResumeMemory (dataLeaf data_walk)
open ServicePilotDenied (TableByte cert_check tbase entry_table link)
open ServicePilotFetchResidue (fillAD fillAD_live fillAD_same)
open ServicePilotTrapLink (walk_stack va_idx tables_upd')
open ServicePilotGprRestore (ready_withReg)

/-- One read miss of A's private data page, retaining the walk's A/D memory. -/
def prime (x : XSt) : XSt := { x with m := fillAD x.m 0x201000 false }

/-- Projected entry to the wrapper after the pilot's five-byte CALL. -/
def post (x : XSt) : XSt := Guest.Shim.pushRA (prime x) 0x200005

structure Warm (b : ByteArray) (x : XSt) : Prop where
  read : (xlate x.m 0x201000 false).1 = some 0x107000
  write : (xlate (prime x).m 0x204ff8 true).1 = some 0x108ff8
  ready : Ready b .a (post x).m
  hit : Guest.Low.Hit .a (post x).m
  stack : Guest.Low.Wrapper.StackHit .a (post x).m
  slot : (post x).m.mem 0x108ff8 = 0x200005
  rsp : (post x).r RSP = 0x204ff8
  regs : ∀ q, q ≠ RSP → (post x).r q = x.r q
  mem : ∀ p, ¬ TableByte .a p → p ≠ 0x108ff8 → (post x).m.mem p = x.m.mem p
  data : ∀ j, j < 4096 → (post x).m.mem (0x107000 + j) = x.m.mem (0x107000 + j)
  ad : ∀ p, p ≠ 0x108ff8 → X86.Ni.Same ((post x).m.mem p) (x.m.mem p)
  cr3 : (post x).m.cr3 = x.m.cr3
  pkru : (post x).m.pkru = x.m.pkru
  cpl : (post x).m.cpl = x.m.cpl
  smap : (post x).m.smap = x.m.smap
  ac : (post x).m.ac = x.m.ac
  nxe : (post x).m.nxe = x.m.nxe
  smep : (post x).m.smep = x.m.smep
  specCtrl : (post x).m.specCtrl = x.m.specCtrl
  btb : (post x).m.btb = x.m.btb
  cf : (post x).cf = x.cf
  zf : (post x).zf = x.zf
  df : (post x).df = x.df

/-- Unlike a load instruction, `fillAD` does not populate the PSC. -/
theorem prime_ready {b : ByteArray} {x : XSt} (r : Ready b .a x.m) :
    Ready b .a (prime x).m := by
  have safe := BootCacheWalk.xmiss_safe r.live r.psc r.tlb r.user 0x201000 false
  exact ⟨fillAD_live r.live _ _,
    BootCacheLive.pscSound_same r.psc (fillAD_same x.m 0x201000 false) rfl rfl,
    ⟨safe.globals, safe.localFrame⟩, r.user⟩

private theorem data_bits (d : Bool) :
    let f := X86.enc (dataLeaf .a) d
    uBit f = true ∧ wBit f = true ∧ pkOf f = 0 ∧ fr f = Placement.dataPA .a := by
  cases d <;> decide

/-- The successful read fills the data entry but leaves the stack VPN cold,
including the global tag. -/
private theorem read_fill {b : ByteArray} {s : MSt} (r : Ready b .a s)
    (ht : s.tlb = fun _ _ => none) (hp : s.psc = fun _ _ _ => none) (hk : s.pkru = 0) :
    let y := fillAD s 0x201000 false
    (xlate s 0x201000 false).1 = some 0x107000 ∧ Guest.Low.Hit .a y ∧
    (∀ q, y.tlb q (vpn 0x204ff8) = none) ∧
    ∀ p, ¬ TableByte .a p → y.mem p = s.mem p := by
  have miss : xlate s 0x201000 false = xmiss s 0x201000 false := by
    simp [xlate, show ¬ KBASE ≤ 0x201000 by decide, hitOk, look, ht]
  have walk : (walkFrom s 0x201000).1 = some (dataLeaf .a) := by
    simp only [walkFrom, X86.start, hp, r.live.activeRoot]
    exact data_walk (cert_check r.live.certified) .a 3 (by decide) s.mem r.live.tables
  have permit : allowed s false true true 0 = true := by simp [allowed, r.user, hk]
  have ok : allowed s false (dataLeaf .a).w (dataLeaf .a).u (dataLeaf .a).pk = true := permit
  let d := dBit ((walkFrom s 0x201000).2.2 (dataLeaf .a).addr)
  let f := X86.enc (dataLeaf .a) d
  have filled : (xmiss s 0x201000 false).2.1 = fun q v =>
      if q = pcid s ∧ v = vpn 0x201000 then some f else none := by
    simp only [xmiss, walk, ok, ite_true, show (dataLeaf .a).g = false from rfl,
      Bool.false_eq_true, ite_false, Bool.false_or, ht]
    rfl
  obtain ⟨hu, hw, hpk, hf⟩ := data_bits d
  refine ⟨?_, ⟨r.user, f, ?_, ?_, hf⟩, ?_, ?_⟩
  · simp only [miss, xmiss, walk, ok, ite_true]; rfl
  · change look (xmiss s 0x201000 false).2.1 (pcid s) (vpn 0x201000) = some f
    simp [look, filled]
  · change allowed s false (wBit (X86.enc (dataLeaf .a) d)) (uBit (X86.enc (dataLeaf .a) d))
      (pkOf (X86.enc (dataLeaf .a) d)) = true
    rw [hu, hw, hpk]; exact permit
  · intro q
    simp [fillAD, filled, show vpn 0x204ff8 ≠ vpn 0x201000 by decide]
  · intro p off
    have e := (ServicePilotStackResidue.xlate_read_mem r 0x201000 p).resolve_right off
    rw [miss] at e
    exact e

/-- The leaf D bit belongs to the active tenant's table pages, not just the
union of both tenants' table windows. -/
private theorem leaf_table {b : ByteArray} (cert : Sys.KBootPages.check b = true)
    (t : Sys.KBootPages.Tenant) (va : Nat) (L : Leaf) :
    ∀ l w u x m, l ≤ 3 → BootCacheLive.Tables b m →
      (walkL va l (tbase t l) w u x m).1 = some L → TableByte t L.addr
  | 0, w, u, x, m, hl, _, hw => by
    rw [walkL] at hw
    split at hw
    · cases Option.some.inj hw; exact entry_table t va 0 hl
    · cases hw
  | l+1, w, u, x, m, hl, tables, hw => by
    rw [walkL] at hw
    split at hw
    · next pres =>
      dsimp only at hw
      split at hw
      · cases Option.some.inj hw; exact entry_table t va (l+1) hl
      · next deep =>
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide))
          pres deep] at hw
        exact leaf_table cert t va L l _ _ _ _ (by omega) (tables_upd' tables _) hw
    · cases hw

private theorem stack_bits {L : Leaf} (hf : L.frame = 0x108000) (hu : L.u = true)
    (hw : L.w = true) (hk : L.pk = 0) :
    let f := X86.enc L true
    dBit f = true ∧ fr f = 0x108000 ∧ wBit f = true ∧ uBit f = true ∧ pkOf f = 0 := by
  cases hx : L.nx <;> simp only [X86.enc, hf, hu, hw, hk, hx] <;> decide

/-- A cold stack write fills a distinct, dirty entry. The stack walk starts
from the tables left by the data miss, not the original tables. -/
private theorem write_fill {b : ByteArray} {s : MSt} (r : Ready b .a s)
    (hp : s.psc = fun _ _ _ => none) (hk : s.pkru = 0)
    (cold : ∀ q, s.tlb q (vpn 0x204ff8) = none) (hit : Guest.Low.Hit .a s) :
    let tr := xlate s 0x204ff8 true
    let y := { s with tlb := tr.2.1 }
    tr.1 = some 0x108ff8 ∧ Guest.Low.Hit .a y ∧ Guest.Low.Wrapper.StackHit .a y ∧
    ∀ p, ¬ TableByte .a p → tr.2.2.2 p = s.mem p := by
  have cert := cert_check r.live.certified
  obtain ⟨i3, i2, i1, i0⟩ := va_idx
  obtain ⟨L, hw, hf, hu, writable, key, ng⟩ :=
    walk_stack cert r.live.tables .a 0x204ff8 i3 i2 i1 i0
  have table := leaf_table cert .a 0x204ff8 L 3 true true false s.mem (by decide) r.live.tables hw
  have walk : (walkFrom s 0x204ff8).1 = some L := by
    simp only [walkFrom, X86.start, hp, r.live.activeRoot]; exact hw
  have miss : xlate s 0x204ff8 true = xmiss s 0x204ff8 true := by
    simp [xlate, show ¬ KBASE ≤ 0x204ff8 by decide, hitOk, look, cold]
  have permit : allowed s true L.w L.u L.pk = true := by
    simp [allowed, writable, hu, key, r.user, hk]
  have filled : (xlate s 0x204ff8 true).2.1 = fun q v =>
      if q = pcid s ∧ v = vpn 0x204ff8 then some (X86.enc L true) else s.tlb q v := by
    simp only [miss, xmiss, walk, permit, ng, ite_true, Bool.false_eq_true, ite_false,
      Bool.true_or]
  obtain ⟨dirty, frame, ew, eu, ek⟩ := stack_bits hf hu writable key
  obtain ⟨user, f, found, allowedF, frameF⟩ := hit
  refine ⟨?_, ⟨user, f, ?_, allowedF, frameF⟩,
    ⟨X86.enc L true, ?_, dirty, frame, ?_⟩, ?_⟩
  · simp only [miss, xmiss, walk, permit, ite_true, hf]; rfl
  · change look (xlate s 0x204ff8 true).2.1 (pcid s) (vpn (Placement.dataVA .a)) = some f
    have ne : vpn (Placement.dataVA .a) ≠ vpn 0x204ff8 := by decide
    simpa only [filled, look, ne, and_false, ite_false] using found
  · change look (xlate s 0x204ff8 true).2.1 (pcid s) (vpn 0x204ff8) = _
    simp [look, filled]
  · intro w
    change allowed s w (wBit (X86.enc L true)) (uBit (X86.enc L true))
      (pkOf (X86.enc L true)) = true
    simp [allowed, ew, eu, ek, r.user, hk]
  · intro p off
    have ne : p ≠ L.addr := fun eq => off (eq ▸ table)
    simp only [miss, xmiss, walk, permit, ite_true, X86.upd, ne, ite_false]
    exact (ServicePilotDenied.walkFrom_writes r.live r.psc 0x204ff8 p).resolve_right off

/-- The actual operands of the shim's internal `st RSP 0`. -/
private def operands (x : XSt) : XSt :=
  let y := x.set 0 0x200005
  y.set RSP (y.r RSP - 8)

private theorem address {x : XSt} (sp : x.r RSP = 0x205000) :
    (operands x).m.reg RSP = 0x204ff8 := by
  change (operands x).r RSP = _
  simp [operands, show RSP ≠ 0 by decide, sp]

private theorem push_ready {b : ByteArray} {x : XSt} (r : Ready b .a x.m)
    (sp : x.r RSP = 0x205000) : Ready b .a (Guest.Shim.pushRA x 0x200005).m := by
  have pre : Ready b .a (operands x).m := ready_withReg r _
  have low : (operands x).m.reg RSP < KBASE := by rw [address sp]; decide
  exact ready_withReg (BootCacheData.Ready.store pre RSP 0 low) _

/-- Normal form of a successful PUSH. It retains the translated memory,
including the dirty update, before writing the return word. -/
private theorem push_eq {x : XSt} (sp : x.r RSP = 0x205000)
    (ok : (xlate x.m 0x204ff8 true).1 = some 0x108ff8) :
    Guest.Shim.pushRA x 0x200005 =
      let tr := xlate x.m 0x204ff8 true
      { x with m := { x.m with
          reg := X86.upd x.m.reg RSP 0x204ff8
          mem := X86.upd tr.2.2.2 0x108ff8 0x200005
          tlb := tr.2.1
          psc := fillPsc x.m 0x204ff8
          dc := dcAcc x.m 0x204ff8 0x108ff8 } } := by
  have tr : xlate (operands x).m 0x204ff8 true = xlate x.m 0x204ff8 true := rfl
  change (let z := x86 (.st RSP 0) (operands x)
          { z with m := { z.m with reg := X86.upd x.m.reg RSP (z.r RSP) } }) = _
  simp only [x86, X86.step, address sp, tr, XSt.r]
  generalize xlate x.m 0x204ff8 true = result at ok ⊢
  rcases result with ⟨_ | p, t, w, m⟩
  · cases ok
  · cases Option.some.inj ok
    simp only [address sp]; rfl

/-- From a cold tenant A user state, a single permitted read fill followed
by the pilot CALL supplies both low-wrapper hits and preserves `Ready`. -/
theorem call_warm {b : ByteArray} {x : XSt} (r : Ready b .a x.m)
    (ht : x.m.tlb = fun _ _ => none) (hp : x.m.psc = fun _ _ _ => none)
    (hk : x.m.pkru = 0) (sp : x.r RSP = 0x205000) : Warm b x := by
  obtain ⟨read, dataHit, cold, readMem⟩ := read_fill r ht hp hk
  have rp := prime_ready r
  obtain ⟨write, hit, stack, writeMem⟩ := write_fill rp hp hk cold dataHit
  have sp' : (prime x).r RSP = 0x205000 := sp
  have eq := push_eq sp' write
  have mem : ∀ p, ¬ TableByte .a p → p ≠ 0x108ff8 → (post x).m.mem p = x.m.mem p := by
    intro p off ne
    simp only [post, eq, X86.upd, ne, ite_false]
    exact (writeMem p off).trans (readMem p off)
  refine { read, write, ready := push_ready rp sp', hit := ?_, stack := ?_, slot := ?_,
           rsp := ?_, regs := ?_, mem, data := ?_, ad := ?_, cr3 := ?_, pkru := ?_,
           cpl := ?_, smap := ?_, ac := ?_, nxe := ?_, smep := ?_, specCtrl := ?_,
           btb := ?_, cf := ?_, zf := ?_, df := ?_ }
  · rw [post, eq]; exact hit
  · rw [post, eq]; exact stack
  · rw [post, eq]; rfl
  · rw [post, eq]; rfl
  · intro q ne
    simp only [post, eq, XSt.r, X86.upd, ne, ite_false]; rfl
  · intro j hj
    exact mem _ (by simp only [TableByte, Sys.KBootPages.root]; omega) (by omega)
  · intro p ne
    simp only [post, eq, X86.upd, ne, ite_false]
    exact (BootCacheLive.xlate_same (prime x).m 0x204ff8 true p).trans
      (fillAD_same x.m 0x201000 false p)
  all_goals rw [post, eq]; rfl

#print axioms prime_ready
#print axioms call_warm

end FormLang.Architecture.ServicePilotCallWarm
