import FormLang.Architecture.ServicePilotPrefixTimer

/-! The private user stack at every live Invoke instruction boundary. CALL
writes the return word on a cold stack page. Its dirty translation survives
all later instructions, and the six PUSHes initialize the words read by the
matching POPs. The decoder, machine and caller are those of one uninterrupted
pilot execution. Byte translations are queries of that same state, not eight
extra memory operations. As in `Guest.RetAccess`, RET reads its target via
`destination`; `exec1 .ret` alone only advances RSP. -/
namespace FormLang.Architecture.ServicePilotInvokeStack
open Backend.X64 Sys.KService Sys.KBootPages
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open BootCacheWalk (Ready)
open Guest.Low.Wrapper (StackHit stackPA pageVA top exitPC stack_translate)
open ServicePilotWitnessElf (pilot pilot_pages)
open ServicePilotLoadedRun (load)
open ServicePilotNormal (Execution guest)
open ServicePilotOneLoad (Decoded)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotCallWarm (prime Warm)
open ServicePilotCallWarm renaming post → afterCall

variable {x g y z out : XSt} {q : Request} {ram : Bytes} {scratch u : St}
  {gf : Nat → Nat} {n pc k v r : Nat} {wr : Bool}

/-- One lane of the access, under the current CR3. The checked walk allows
reads and writes, not instruction fetch. -/
structure StackByte (y : XSt) (wr : Bool) (v a : Nat) : Prop where
  frame : frame Placement.sp v
  own : privateByte .a a
  isolated : ¬ privateByte .b a
  live : (X86.xlate y.m v wr).1 = some a
  image : ∀ t p, Walk pilot (y.m.cr3 / 4096) t v p ↔ t ≠ .fetch ∧ p = a

/-- The entire aligned quadword, not just its first byte, is in A's stack. -/
structure Slot (y : XSt) (wr : Bool) (v : Nat) : Prop where
  virtual : 0x204fc8 ≤ v ∧ v + 8 ≤ 0x205000
  physical : 0x108fc8 ≤ stackPA .a v ∧ stackPA .a v + 8 ≤ 0x109000
  aligned : v % 8 = 0 ∧ stackPA .a v % 8 = 0
  translation : (X86.xlate y.m v wr).1 = some (stackPA .a v)
  bytes : ∀ i < 8, StackByte y wr (v + i) (stackPA .a v + i)

private theorem slot_of (ready : Ready pilot .a y.m) (lo : 0x204fc8 ≤ v)
    (hi : v ≤ top) (align : v % 8 = 0)
    (live : ∀ a, frame Placement.sp a → (X86.xlate y.m a wr).1 = some (stackPA .a a)) :
    Slot y wr v := by
  unfold top at hi
  have cr : y.m.cr3 / 4096 = jobCR3 pilot .a / 4096 := by
    rw [ServicePilotSupContext.pilot_cr3, Nat.mul_div_cancel _ (by decide)]
    have := ready.live.activeRoot
    unfold X86.root at this
    omega
  refine ⟨by omega, by simp only [stackPA, pageVA, root]; omega,
    ⟨align, by simp only [stackPA, pageVA, root]; omega⟩,
    live v ((Placement.frame_bytes _).2 (by omega)), ?_⟩
  intro i hi'
  have f : frame Placement.sp (v+i) := (Placement.frame_bytes _).2 (by omega)
  have pa : stackPA .a (v+i) = stackPA .a v + i := by unfold stackPA pageVA; omega
  refine ⟨f, ?_, ?_, by rw [← pa]; exact live _ f, ?_⟩
  · simp only [privateByte, stackPA, pageVA, root]; omega
  · simp only [privateByte, stackPA, pageVA, root]; omega
  · intro t p
    rw [cr, Placement.stack_walk pilot_pages .a t f, ← pa]; rfl

private theorem cached (ready : Ready pilot .a y.m) (hit : StackHit .a y.m)
    (lo : 0x204fc8 ≤ v) (hi : v ≤ top) (align : v % 8 = 0) (w : Bool) : Slot y w v :=
  slot_of ready lo hi align fun _ f => congrArg Prod.fst (stack_translate hit f w)

/-- The data-page read fill has not populated this VPN. Check the same
private stack walk for every byte, without assuming a preexisting hit. -/
private theorem cold (h : ServicePilotGuestDecode.Entry pilot q g) (a : Nat)
    (f : frame Placement.sp a) :
    (X86.xlate (prime g).m a true).1 = some (stackPA .a a) := by
  rw [Placement.frame_bytes] at f
  have ready := ServicePilotCallWarm.prime_ready h.ready
  have miss (tag : Nat) : (prime g).m.tlb tag (X86.vpn a) = none := by
    have ne : X86.vpn a ≠ X86.vpn 0x201000 := by unfold X86.vpn; omega
    exact (ServicePilotTlbKeep.xmiss_other g.m 0x201000 false (q := tag) ne).trans
      (by rw [h.ht])
  have idx (l : Nat) : X86.idx a l = X86.idx 0x204ff8 l := by
    have page : a / 2^12 = 0x204ff8 / 2^12 := by omega
    simp only [X86.idx, Nat.pow_add, ← Nat.div_div_eq_div_mul, page]
  obtain ⟨leaf, walk, frameEq, user, write, key, _⟩ := ServicePilotTrapLink.walk_stack
    (ServicePilotDenied.cert_check ready.live.certified) ready.live.tables .a a
    (idx 3) (idx 2) (idx 1) (idx 0)
  have path : (X86.walkFrom (prime g).m a).1 = some leaf := by
    rw [ServicePilotResetHits.walkFrom_leaf ready.psc, ready.live.activeRoot]; exact walk
  have allow : X86.allowed (prime g).m true leaf.w leaf.u leaf.pk = true := by
    have pk : (prime g).m.pkru = 0 := h.hk
    simp [X86.allowed, user, write, key, ready.user, pk]
  have low : ¬ X86.KBASE ≤ a := by unfold X86.KBASE; omega
  simp only [X86.xlate, low, ite_false, X86.hitOk, X86.look, miss, Bool.false_eq_true,
    X86.xmiss, path, allow, ite_true, frameEq, stackPA, show a % 4096 = a - pageVA by
      unfold pageVA; omega]

structure Call (g : XSt) : Prop where
  rsp : (prime g).r RSP = 0x205000
  write : Slot (prime g) true ((prime g).r RSP - 8)
  pushed : (afterCall g).r RSP = 0x204ff8
  slot : (afterCall g).m.mem 0x108ff8 = 0x200005
  hit : StackHit .a (afterCall g).m

private theorem cold_call (h : ServicePilotGuestDecode.Entry pilot q g) (w : Warm pilot g) :
    Call g := by
  have sp : (prime g).r RSP = 0x205000 := h.sp
  refine ⟨sp, ?_, w.rsp, w.slot, w.stack⟩
  rw [sp]
  exact slot_of (y := prime g) (ServicePilotCallWarm.prime_ready h.ready) (by decide)
    (by decide) (by decide) (cold h)

/-- The five-byte CALL commits its own fall-through address. -/
theorem call (e : Execution pilot q x scratch (load pilot ram) gf u z out n) :
    Call (guest pilot x u) :=
  cold_call e.start.entry e.run.warm

/-! Index the live save area by the number of outstanding PUSHes. Besides
checking the stack effects, check which register belongs to each slot on
both edges of every branch. No invariant on the guest's data cursor is
needed to keep the stack hit or preserve the stored values. -/
private def depth (p : Int) : Nat := min 6 (min p.toNat (exitPC - p).toNat)

private theorem bound (p : Int) : depth p ≤ 6 := Nat.min_le_left ..

private def addr (j : Nat) : Nat := 0x204ff8 - 8*j

private def steady (p j : Int) : Bool := decide (6 ≤ j ∧ depth j = depth p)

private def valid (p : Int) : XInstr → Bool
  | .push r => decide (p < 6 ∧ saved[depth p]? = some r ∧ depth (p+1) = depth p + 1)
  | .pop r => decide (6 ≤ p+1 ∧ saved[depth (p+1)]? = some r ∧ depth p = depth (p+1) + 1)
  | .ret => decide (depth p = 0 ∧ p = exitPC)
  | .jz d => steady p (p+1) && steady p (p+d)
  | .jmp d => steady p (p+d)
  | .st .. | .stn .. | .ldz .. => false
  | .movI d _ | .lea d .. | .leaS d .. | .ld d _ | .movR d _ | .zero d
  | .subR d _ | .cmovb d _ => steady p (p+1) && RSP != d
  | _ => steady p (p+1)

private theorem layout : Invoke.program.zipIdx.all (fun z => valid z.2 z.1) := by
  decide +kernel

private theorem site {p i} (f : fetchX Invoke.program p = some i) : valid p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i, p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx, f])
  simpa only [Int.toNat_of_nonneg hp] using List.all_eq_true.mp layout _ m

variable {p j : Int}

private structure Inv (g : XSt) (p : Int) (y : XSt) : Prop where
  hit : StackHit .a y.m
  sp : y.r RSP = addr (depth p)
  regs : p < 6 → ∀ r, r ≠ RSP → y.r r = g.r r
  slot : y.m.mem 0x108ff8 = 0x200005
  words : ∀ i r, i < depth p → saved[i]? = some r →
    y.m.mem (stackPA .a (addr (i+1))) = g.r r

private theorem not_sp {i : Nat} (hr : saved[i]? = some r) : r ≠ RSP :=
  (by decide : ∀ d ∈ saved, d ≠ RSP) r (List.mem_of_getElem? hr)

private theorem Inv.start (w : Warm pilot g) : Inv g 0 (afterCall g) :=
  ⟨w.stack, w.rsp, fun _ => w.regs, w.slot, fun _ _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem Inv.keep (s : Inv g p y) (edge : 6 ≤ j ∧ depth j = depth p)
    (hit : StackHit .a z.m) (sp : z.r RSP = y.r RSP)
    (mem : ∀ a, privateByte .a a → z.m.mem a = y.m.mem a) : Inv g j z := by
  refine ⟨hit, by rw [sp, s.sp, edge.2], fun h => (Int.not_lt.mpr edge.1 h).elim,
    (mem _ (by decide)).trans s.slot, ?_⟩
  intro i r hi hr
  rw [edge.2] at hi
  have := bound p
  exact (mem _ (by simp only [privateByte, root, stackPA, addr, pageVA]; omega)).trans
    (s.words i r hi hr)

/-- Even a load from an arbitrary VA keeps the dirty stack translation:
a different VPN cannot replace it, and this VPN already hits. A/D writes
from a miss are confined to tables, not saved stack words. -/
private theorem Inv.load (s : Inv g p y) (ready : Ready pilot .a y.m)
    (edge : 6 ≤ j ∧ depth j = depth p) (d a : Nat) (ne : RSP ≠ d) :
    Inv g j (exec1 (.ld d a) y) := by
  obtain ⟨f, look, dirty, base, allow⟩ := s.hit
  have kept : X86.look (X86.xlate y.m (y.m.reg a) false).2.1 (X86.pcid y.m) (X86.vpn top) =
      some f := by
    by_cases same : X86.vpn top = X86.vpn (y.m.reg a)
    · have hit : X86.hitOk y.m (y.m.reg a) false = true := by
        simp [X86.hitOk, ← same, look]
      rw [ServicePilotTlbKeep.xlate_hit _ _ _ hit, look]
    exact (ServicePilotTlbKeep.look_other _ _ _ same).trans look
  have mem (v : Nat) (hv : privateByte .a v) :
      (X86.xlate y.m (y.m.reg a) false).2.2.2 v = y.m.mem v :=
    (ServicePilotStackResidue.xlate_read_mem ready (y.m.reg a) v).resolve_right
      (ServicePilotStackResidue.reach_not_table (t := .a) (.inr hv))
  apply s.keep edge
  · simp only [exec1, x86, X86.step]
    generalize X86.xlate y.m (y.m.reg a) false = tr at kept ⊢
    rcases tr with ⟨_ | _, _, _, _⟩ <;> exact ⟨f, kept, dirty, base, allow⟩
  · simp only [exec1, x86, X86.step, XSt.r]; split <;> simp [X86.upd, ne]
  · simp only [exec1, x86, X86.step]
    generalize X86.xlate y.m (y.m.reg a) false = tr at mem ⊢
    rcases tr with ⟨_ | _, _, _, _⟩ <;> exact mem

private theorem push_eq (hit : StackHit .a y.m) (hr : r ≠ RSP)
    (frame : frame Placement.sp (y.r RSP - 8)) :
    let z := exec1 (.push r) y
    StackHit .a z.m ∧ z.r RSP = y.r RSP - 8 ∧ (∀ d, d ≠ RSP → z.r d = y.r d) ∧
    z.m.mem = X86.upd y.m.mem (stackPA .a (y.r RSP - 8)) (y.r r) := by
  let t := y.set RSP (y.r RSP - 8)
  have sp : t.m.reg RSP = y.r RSP - 8 := by change t.r RSP = _; simp [t]
  have val : t.m.reg r = y.r r := by change t.r r = _; simp [t, hr]
  have tr := stack_translate (m := t.m) hit frame true
  rw [show exec1 (.push r) y = x86 (.st RSP r) t from rfl]
  simp only [x86, X86.step, sp, tr, val]
  refine ⟨hit, sp, ?_, rfl⟩
  intro d hd
  change t.r d = _
  simp [t, hd]

private theorem pop_eq (hit : StackHit .a y.m) (hr : r ≠ RSP)
    (frame : frame Placement.sp (y.r RSP)) :
    let z := exec1 (.pop r) y
    StackHit .a z.m ∧ z.r RSP = y.r RSP + 8 ∧ z.m.mem = y.m.mem ∧
    z.r r = y.m.mem (stackPA .a (y.r RSP)) := by
  have tr := stack_translate (v := y.m.reg RSP) hit frame false
  simp only [exec1, x86, X86.step, tr]
  exact ⟨hit, by simp, rfl, by simp [XSt.set, XSt.r, X86.upd, hr]⟩

private theorem Inv.room (s : Inv g p y) (lt : depth p < 6) :
    frame Placement.sp (y.r RSP - 8) := by
  rw [Placement.frame_bytes, s.sp]; unfold addr; omega

private theorem Inv.push (s : Inv g p y) (early : p < 6) (src : saved[depth p]? = some r)
    (edge : depth (p+1) = depth p + 1) : Inv g (p+1) (exec1 (.push r) y) := by
  have lt : depth p < 6 := by have := bound (p+1); omega
  obtain ⟨hit, sp, regs, mem⟩ := push_eq s.hit (not_sp src) (s.room lt)
  have pos : y.r RSP - 8 = addr (depth p + 1) := by rw [s.sp]; unfold addr; omega
  rw [pos] at sp mem
  refine ⟨hit, by rw [sp, edge], fun _ d hd => (regs d hd).trans (s.regs early d hd), ?_, ?_⟩
  · have ne : 0x108ff8 ≠ stackPA .a (addr (depth p + 1)) := by
      simp only [stackPA, pageVA, root, addr]; omega
    rw [mem, X86.upd, ite_eq_right ne, s.slot]
  · intro i d hi hd
    rw [edge] at hi
    by_cases eq : i = depth p
    · subst i
      cases Option.some.inj (hd.symm.trans src)
      rw [mem, X86.upd, ite_eq_left rfl, s.regs early _ (not_sp hd)]
    have ne : stackPA .a (addr (i+1)) ≠ stackPA .a (addr (depth p + 1)) := by
      unfold stackPA pageVA addr; omega
    rw [mem, X86.upd, ite_eq_right ne, s.words i d (by omega) hd]

private theorem Inv.pop (s : Inv g p y) (past : 6 ≤ p+1) (dst : saved[depth (p+1)]? = some r)
    (edge : depth p = depth (p+1) + 1) : Inv g (p+1) (exec1 (.pop r) y) := by
  have := bound p
  have f : frame Placement.sp (y.r RSP) := by rw [Placement.frame_bytes, s.sp]; unfold addr; omega
  obtain ⟨hit, sp, mem, _⟩ := pop_eq s.hit (not_sp dst) f
  refine ⟨hit, by rw [sp, s.sp]; unfold addr; omega, fun h => (Int.not_lt.mpr past h).elim,
    by rw [mem, s.slot], ?_⟩
  intro i d hi hd
  rw [mem, s.words i d (by omega) hd]

private theorem Inv.step {i : XInstr} (s : Inv g p y) (ready : Ready pilot .a y.m)
    (ok : valid p i) (a : next i p y = some j) : Inv g j (exec1 i y) := by
  cases i <;> simp only [valid, steady, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Bool.false_eq_true] at ok <;> try contradiction
  all_goals simp only [next, Option.some.injEq] at a <;> try contradiction
  all_goals subst j
  case push => exact s.push ok.1 ok.2.1 ok.2.2
  case pop => exact s.pop ok.1 ok.2.1 ok.2.2
  case ld => exact s.load ready ok.1 _ _ ok.2
  case jz => split <;> first | exact s.keep ok.2 s.hit rfl (fun _ _ => rfl)
                             | exact s.keep ok.1 s.hit rfl (fun _ _ => rfl)
  case cmovb =>
    simp only [exec1]; split <;> refine s.keep ok.1 s.hit ?_ (fun _ _ => rfl) <;> simp [ok.2]
  all_goals first | exact s.keep ok s.hit rfl (fun _ _ => rfl)
                  | refine s.keep ok.1 s.hit ?_ (fun _ _ => rfl)
  all_goals simp [exec1, x86_mov, x86_add, XSt.set, XSt.r, X86.upd, ok.2]

private theorem along (w : Warm pilot g) (pre : XSteps Invoke.program 0 (afterCall g) p y k)
    (s : Inv g p y) (path : XSteps Invoke.program p y j z n) : Inv g j z := by
  induction path generalizing k with
  | refl => exact s
  | step f a _ ih =>
    have ready := ServicePilotInvokeReady.ready_prefix w.ready (by rw [w.rsp]; decide) pre
    exact ih (pre.trans (.one f a)) (s.step ready (site f) a)

structure Push (g y : XSt) (r : Nat) : Prop where
  index : ∃ i, saved[i]? = some r ∧ y.r RSP - 8 = top - 8*(i+1)
  access : Slot y true (y.r RSP - 8)
  source : y.r r = g.r r
  fit : g.r r < W
  sp : (exec1 (.push r) y).r RSP = y.r RSP - 8
  write : (exec1 (.push r) y).m.mem = X86.upd y.m.mem (stackPA .a (y.r RSP - 8)) (g.r r)

structure Pop (g y : XSt) (r : Nat) : Prop where
  index : ∃ i, saved[i]? = some r ∧ y.r RSP = top - 8*(i+1)
  access : Slot y false (y.r RSP)
  initialized : y.m.mem (stackPA .a (y.r RSP)) = g.r r
  fit : g.r r < W
  sp : (exec1 (.pop r) y).r RSP = y.r RSP + 8
  result : (exec1 (.pop r) y).r r = g.r r
  unchanged : (exec1 (.pop r) y).m.mem = y.m.mem

structure Ret (y : XSt) (pc len : Nat) : Prop where
  site : pc = 0x2001a1 ∧ len = 1
  sp : y.r RSP = 0x204ff8
  access : Slot y false (y.r RSP)
  initialized : y.m.mem (stackPA .a (y.r RSP)) = 0x200005
  target : Guest.RetAccess.destination y = some 0x200005
  popped : (exec1 .ret y).r RSP = 0x205000

/-- `g` is the caller's guest state before the shim CALL. Each still-live
save slot holds the corresponding original GPR, regardless of initial RAM. -/
structure Prefix (g y : XSt) (pc : Nat) : Prop where
  user : y.m.cpl = 3
  stack : 0x204fc8 ≤ y.r RSP ∧ y.r RSP ≤ 0x204ff8
  aligned : y.r RSP % 8 = 0
  hit : StackHit .a y.m
  slot : y.m.mem 0x108ff8 = 0x200005
  initialized : ∀ i r, saved[i]? = some r → y.r RSP ≤ top - 8*(i+1) →
    y.m.mem (stackPA .a (top - 8*(i+1))) = g.r r
  next : ∃ i len, decodeAt (bytes y) pc = some (i, len)
  push : ∀ {r len}, decodeAt (bytes y) pc = some (.push r, len) → Push g y r
  pop : ∀ {r len}, decodeAt (bytes y) pc = some (.pop r, len) → Pop g y r
  ret : ∀ {len}, decodeAt (bytes y) pc = some (.ret, len) → Ret y pc len

private theorem Inv.write (s : Inv g p y) (ready : Ready pilot .a y.m) (fit : ∀ d, g.r d < W)
    (ok : valid p (.push r)) : Push g y r := by
  simp only [valid, decide_eq_true_eq] at ok
  have lt : depth p < 6 := by have := bound (p+1); omega
  have src := s.regs ok.1 r (not_sp ok.2.1)
  obtain ⟨_, sp, _, mem⟩ := push_eq s.hit (not_sp ok.2.1) (s.room lt)
  rw [src] at mem
  refine ⟨⟨depth p, ok.2.1, ?_⟩, cached ready s.hit ?_ ?_ ?_ true, src, fit r, sp, mem⟩
  all_goals simp only [s.sp, addr, top]; omega

private theorem Inv.read (s : Inv g p y) (fit : ∀ d, g.r d < W)
    (access : Slot y false (y.r RSP)) (ok : valid p (.pop r)) : Pop g y r := by
  simp only [valid, decide_eq_true_eq] at ok
  have eq : y.r RSP = addr (depth (p+1)+1) := by rw [s.sp, ok.2.2]
  have init : y.m.mem (stackPA .a (y.r RSP)) = g.r r := by
    rw [eq]; exact s.words _ _ (by omega) ok.2.1
  have f := (access.bytes 0 (by decide)).frame
  obtain ⟨_, sp, mem, val⟩ := pop_eq s.hit (not_sp ok.2.1) f
  exact ⟨⟨_, ok.2.1, eq⟩, access, init, fit r, sp, val.trans init, mem⟩

private theorem Inv.ret (s : Inv g p y) (access : Slot y false (y.r RSP))
    (pos : ServicePilotInvokeBytes.rip p = pc) (ok : valid p .ret) : Ret y pc 1 := by
  simp only [valid, decide_eq_true_eq] at ok
  have sp : y.r RSP = 0x204ff8 := by rw [s.sp, ok.1]; rfl
  have init : y.m.mem (stackPA .a (y.r RSP)) = 0x200005 := by rw [sp]; exact s.slot
  refine ⟨⟨?_, rfl⟩, sp, access, init, ?_, ?_⟩
  · rw [← pos, ok.2]; exact (ServicePilotInvokeBytes.terminal ServicePilotInvokeBytes.pilot_check).1
  · have f : frame Placement.sp (y.r RSP) := (access.bytes 0 (by decide)).frame
    rw [Guest.RetAccess.destination, stack_translate s.hit f false]
    exact congrArg some init
  · change y.r RSP + 8 = _
    rw [sp]

/-- Byte relocation only changes branches, not stack operations. -/
private def Checked (p : Int) (len : Nat) : XInstr → Prop
  | .push r => valid p (.push r)
  | .pop r => valid p (.pop r)
  | .ret => valid p .ret ∧ len = 1
  | _ => True

private theorem relocated {op : XInstr} (ok : valid p op) (o : Int) :
    Checked p (blen op) (withRel o op) := by
  cases op <;> first | exact True.intro | exact ok | exact ⟨ok, rfl⟩

private theorem checked (more : XSteps Invoke.program p y exitPC z n)
    (pos : ServicePilotInvokeBytes.rip p = pc)
    (agree : decodeAt (bytes y) pc = decodeAt (load pilot ram) pc) {i len}
    (dec : decodeAt (bytes y) pc = some (i,len)) : Checked p len i := by
  have f : ∃ op, fetchX Invoke.program p = some op := by
    cases more with
    | refl => exact ⟨_, Guest.Low.Wrapper.terminal⟩
    | step f _ _ => exact ⟨_, f⟩
  obtain ⟨op, f⟩ := f
  have eq : ServicePilotInvokeBytes.decodeAt pilot (ServicePilotInvokeBytes.rip p) = _ :=
    ServicePilotInvokeBytes.instruction ServicePilotInvokeBytes.pilot_check f
  rw [agree, ← pos, ServicePilotLoadedText.decode_eq ram (ServicePilotInvokeBytes.bounds f).1,
    eq] at dec
  cases dec
  exact relocated (site f) _

/-- No supplied stack hit, contents, lifted instruction, or bound on RSP.
Includes the empty prefix just after CALL and the full one just before RET. -/
theorem every_prefix (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (d : Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k) :
    Prefix (guest pilot x u) y pc := by
  have t := ServicePilotPrefixTimer.every_prefix e d seg
  have live := d.run.every_prefix seg
  have trace := (ServicePilotLoadedText.trace_iff ram).mp (d.run.trace_iff.mp seg)
  obtain ⟨_, _, _, p, path, pos, more⟩ := ServicePilotGuestDecode.every_prefix
    ServicePilotInvokeBytes.pilot_check e.run trace
  have s := along e.run.warm .refl (.start e.run.warm) path
  have aligned : y.r RSP % 8 = 0 := by have := t.aligned; omega
  have access := cached t.ready s.hit t.stack.1 t.stack.2 aligned false
  obtain ⟨i, len, dec, _⟩ := live.next
  refine ⟨t.ready.user, t.stack, aligned, s.hit, s.slot, ?_, ⟨i, len, dec⟩, ?_, ?_, ?_⟩
  · intro j r hr below
    rw [s.sp] at below
    have := bound p
    exact s.words j r (by unfold addr top at below; omega) hr
  · intro r len h
    exact s.write t.ready e.start.entry.fit (checked more pos live.agree h)
  · intro r len h
    exact s.read e.start.entry.fit access (checked more pos live.agree h)
  · intro len h
    obtain ⟨ok, rfl⟩ := checked more pos live.agree h
    exact s.ret access pos ok

#print axioms call
#print axioms every_prefix

end FormLang.Architecture.ServicePilotInvokeStack
