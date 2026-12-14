import FormLang.Architecture.ServicePilotSiteRun

/-! Discharging `BootCallSite.Ready (loadedSt pilot x0 ram) false keep`, the
caller premise of `ServicePilotSiteRun.run`, from the pilot instructions that
precede 0x100310 and from hardware walks of the loaded A paging root.

* `setup_bytes`/`setup_bytes'`/`yield_bytes`: the pilot bytes at 0x100307,
  0x100295 and 0x1002fa decode (`decodePre`) to `mov rdi,rbx; mov rsi,[rbx+0x10];
  xor edx,edx` and `mov rdx,rbx; test rdx,rdx; jne 0x100310`.
* `setup_run`/`yield_run`: under the projected semantics (`exec1` MOV/XOR/TEST,
  the displaced load as `exec1 .ld` through `T`) they give RDI = token false,
  RSI = `[token false + 0x10]` = token true in the loaded image
  (`peer_loaded`), RDX = 0 (A path, `keep = false`) or RBX = token false
  (yield path, `keep = true`, JNE taken), RSP = stack false + 8 from the RSP
  check at 0x10026c, DF unchanged.
* `walk_img`/`walkFrom_eq`: on any CPL 0 state under `jobCR3 pilot .a` with no
  PSC entries for its PCID and memory equal to the image on 0x101000..0x117000,
  the walks of the stack slot, A slot, B slot and `next` all reach the
  supervisor, writable, non-global 2 MiB leaf at 0x105000 mapping them to
  themselves. `fill_hit`/`fill_keep`/`filled_hits`: a miss fill (`X86.xmiss`)
  on each yields every `Hit` that `Ready` needs.
* `run_drop`, `run_keep`, `run_drop_walked`: composition with
  `ServicePilotSiteRun.run`.

Remaining premises, exactly:
1. Registers at the setup entry: RBX = token false (loaded at 0x10025d from
   0x101128, which is 0 in the cold image, so it is a runtime store),
   RSP = RBX + 0x3f50 (the check at 0x10026c passed and the calls at
   0x100290/0x100302 return balanced), DF = 0 (CLD at 0x100239).
2. Memory at the setup entry is the freshly loaded image (no earlier writes:
   the timer path DECQ at 0x1002b1, the calls at 0x100290/0x100302 and the
   A/D bits set by the walks are not modeled).
3. `run_keep`: `FlagsOnly`, i.e. the compare chain 0x10029e..0x1002f8 only
   changes flags (true for the vector-0x80 path, not the timer DECQ).
4. TLB: either `Hits y.m` (`run_drop`, `run_keep`) or (`run_drop_walked`)
   CR3 = jobCR3 pilot .a, CPL ≠ 3, no PSC entries for the PCID, and the TLB
   being the result of the four fills `filled` (no eviction between them and
   the site; fills discard the A/D-bit memory writes).
5. As in `ServicePilotSiteRun.run`: `q.count ≤ 256`, `Resume q`, projected
   MOV/SHR/CALL/RET semantics; fetch, interrupts, i-cache outside the model. -/

namespace FormLang.Architecture.ServicePilotCallerReady
open Backend.X64 Backend.X64.Dispatch.Low
open BootPair (token result slot resume)
open BootWrapped (stack)
open BootByteWalk (word)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLoadedRun (loadedSt load)

/-! ## Decoding the argument setup -/

/-- The register forms used before the site. Register numbers are the x86
encodings, which are the `XSt` register indices. -/
inductive Pre
  | movR (d s : Nat)
  | ldD (d b disp : Nat)
  | zero (r : Nat)
  | test (r : Nat)
  | jne (rel : Nat)
  deriving DecidableEq, Repr

/-- REX.W `89 /r` and `8B /r` with mod 11 or mod 01 (disp8, no SIB),
`31 /r` with equal operands (32-bit XOR zeroing), REX.W `85 /r` with equal
operands, and `75 rel8` with a forward displacement. Everything else is rejected. -/
def decodePre : List Nat → Option (List Pre)
  | [] => some []
  | 0x48 :: 0x89 :: m :: rest =>
    if m / 64 = 3 then (Pre.movR (m % 8) (m / 8 % 8) :: ·) <$> decodePre rest else none
  | 0x48 :: 0x8b :: m :: d :: rest =>
    if m / 64 = 1 ∧ m % 8 ≠ 4 ∧ d < 128 then
      (Pre.ldD (m / 8 % 8) (m % 8) d :: ·) <$> decodePre rest else none
  | 0x31 :: m :: rest =>
    if m / 64 = 3 ∧ m % 8 = m / 8 % 8 then (Pre.zero (m % 8) :: ·) <$> decodePre rest else none
  | 0x48 :: 0x85 :: m :: rest =>
    if m / 64 = 3 ∧ m % 8 = m / 8 % 8 then (Pre.test (m % 8) :: ·) <$> decodePre rest else none
  | 0x75 :: r :: rest =>
    if r < 128 then (Pre.jne r :: ·) <$> decodePre rest else none
  | _ => none

def bytesAt (a e : Nat) : List Nat := (pilot.extract a e).data.toList.map UInt8.toNat

/-- 0x100307 (fall-through after the call at 0x100302) and 0x100295 (after the
EOI/acknowledge branch) hold the same three instructions:
`mov rdi,rbx; mov rsi,[rbx+0x10]; xor edx,edx`. -/
def setup : List Pre := [.movR 7 3, .ldD 6 3 0x10, .zero 2]

/-- 0x1002fa: `mov rdx,rbx; test rdx,rdx; jne 0x100310`. -/
def yieldTail : List Pre := [.movR 2 3, .test 2, .jne 0x0e]

theorem setup_bytes : decodePre (bytesAt 0x1307 0x1310) = some setup := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

theorem setup_bytes' : decodePre (bytesAt 0x1295 0x129e) = some setup := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

theorem yield_bytes : decodePre (bytesAt 0x12fa 0x1302) = some yieldTail := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

/-- The JNE at 0x100300 targets the site. -/
theorem yield_target : 0x100300 + 2 + 0x0e = 0x100310 := rfl

/-! ## Projected semantics -/

/-- `mov rd,[rb+disp]` through the scratch register `T`, restored afterwards
(as `BootCallSite.call` does for its pushed value). -/
def ldDisp (d b disp : Nat) (t : XSt) : XSt :=
  (exec1 (.ld d T) (t.set T (t.r b + disp))).set T (t.r T)

def sem : Pre → XSt → XSt
  | .movR d s, t => exec1 (.movR d s) t
  | .ldD d b disp, t => ldDisp d b disp t
  | .zero r, t => exec1 (.zero r) t
  | .test r, t => exec1 (.test r) t
  | .jne _, t => t

def runPre (ps : List Pre) (t : XSt) : XSt := ps.foldl (fun t p => sem p t) t

theorem ldDisp_eq (d b disp : Nat) (t : XSt) (h : Hit t.m (t.r b + disp) false) :
    ldDisp d b disp t =
      ((touch (t.set T (t.r b + disp)) (t.r b + disp)).set d (t.m.mem (t.r b + disp))).set T
        (t.r T) := by
  unfold ldDisp; rw [show T = 14 from rfl, load t d _ h]

/-- A read hit anywhere on the page of a hit. -/
theorem Hit.page {m : X86.MSt} {a a' : Nat} {w : Bool} (h : Hit m a w)
    (same : a' / 4096 = a / 4096) (lo : a' < X86.KBASE) : Hit m a' false := by
  obtain ⟨-, f, look, -, perm, addr⟩ := h
  refine ⟨lo, f, by rw [X86.vpn, same]; exact look, rfl, ?_, by omega⟩
  simp only [X86.allowed] at perm ⊢
  generalize X86.wBit f = bw at *; generalize X86.uBit f = bu at *
  generalize decide (m.cpl = 3) = bc at *; generalize m.smap = bs at *; generalize m.ac = ba at *
  generalize (m.pkru / 2 ^ (2 * X86.pkOf f) % 2 == 0) = bp at *
  generalize (m.pkru / 2 ^ (2 * X86.pkOf f + 1) % 2 == 0) = bq at *
  revert perm; revert bw bu bc bs ba bp bq w; decide

/-- The four translations that `BootCallSite.Ready` caches. -/
structure Hits (m : X86.MSt) : Prop where
  page : ∀ w, Hit m (stack false) w
  cur : Hit m (8*slot false) true
  other : Hit m (8*slot true) false
  dest : ∀ w, Hit m (8*result) w

theorem Hits.stable {t v : XSt} (p : Stable t v) (h : Hits t.m) : Hits v.m :=
  ⟨fun w => p.hit (h.page w), p.hit h.cur, p.hit h.other, fun w => p.hit (h.dest w)⟩

/-- Entry state of the setup: RBX holds A's record (`token false`, loaded at
0x10025d from 0x101128), RSP passed the check at 0x10026c, DF cleared by CLD at
0x100239. -/
structure Entry (y : XSt) : Prop where
  rbx : y.r 3 = token false
  sp : y.r RSP = y.r 3 + 0x3f50
  df : y.df = false
  peer : y.m.mem (y.r 3 + 0x10) = token true
  hits : Hits y.m

theorem setup_run {y : XSt} (e : Entry y) :
    let s := runPre setup y
    s.r 7 = token false ∧ s.r 6 = token true ∧ s.r 2 = 0 ∧ s.r 3 = token false ∧
    s.r RSP = stack false + 8 ∧ s.df = false ∧ s.m.mem = y.m.mem ∧ Stable y s := by
  have hit : Hit y.m (y.r 3 + 0x10) false :=
    Hit.page e.hits.cur (by rw [e.rbx]; decide) (by rw [e.rbx]; decide)
  have t1 : (exec1 (.movR 7 3) y).r 3 + 0x10 = y.r 3 + 0x10 := by
    simp [exec1, XSt.r, XSt.set, X86.upd]
  have hit1 : Hit (exec1 (.movR 7 3) y).m ((exec1 (.movR 7 3) y).r 3 + 0x10) false := by
    rw [t1]; exact hit
  simp only [runPre, setup, List.foldl, sem]
  rw [ldDisp_eq _ _ _ _ hit1, t1]
  have sp := e.sp; have df := e.df; have rbx := e.rbx; have pe := e.peer
  simp only [XSt.r, RSP] at sp rbx pe
  rw [rbx] at sp pe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [exec1, touch, XSt.r, XSt.set, X86.upd, T, RSP, sp, df, rbx, pe] <;>
    first | decide | constructor <;> rfl

/-- The A path (`keep = false`): fall-through setup at 0x100307. -/
theorem ready_drop {y : XSt} (e : Entry y) : BootCallSite.Ready (runPre setup y) false false := by
  obtain ⟨di, si, dx, -, sp, df, -, st⟩ := setup_run e
  have h := e.hits.stable st
  exact ⟨di, si, dx, sp, df, h.page, h.cur, h.other, h.dest⟩

/-- Flag-only state change: the compare chain 0x10029e..0x1002f8 on the
vector-0x80 path (CMP/Jcc only; the DECQ at 0x1002b1 is on the timer path). -/
def FlagsOnly (s z : XSt) : Prop := z.m = s.m ∧ z.df = s.df

theorem yield_run {y z : XSt} (e : Entry y) (f : FlagsOnly (runPre setup y) z) :
    let s := runPre yieldTail z
    BootCallSite.Ready s false true ∧ s.zf = false ∧ s.m.mem = y.m.mem := by
  obtain ⟨di, si, -, bx, sp, df, mem, st⟩ := setup_run e
  have h := e.hits.stable st
  obtain ⟨fm, fd⟩ := f
  generalize runPre setup y = s at di si bx sp df mem h fm fd
  have hz : Hits z.m := fm ▸ h
  have zs : Stable z (runPre yieldTail z) := by constructor <;> rfl
  have h' := hz.stable zs
  simp only [XSt.r, RSP] at di si bx sp
  rw [← fm] at di si bx sp mem
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h'.page, h'.cur, h'.other, h'.dest⟩, ?_, ?_⟩ <;>
    simp [runPre, yieldTail, sem, exec1, XSt.set, XSt.r, X86.upd, RSP, di, si, bx, sp, fd, df,
      mem, resume] <;> decide

/-! ## Loaded memory -/

/-- `[rbx+0x10]` in the loaded image is B's token (A's record names its peer). -/
theorem peer_loaded (ram : BootByteWalk.Bytes) :
    word (load pilot ram) (token false + 0x10) = token true := by
  rw [ServicePilotLoadedRun.cold ServicePilotLoadedRun.pilot_segments ram _ (by decide)
    (by decide)]
  simp only [BootCacheWalk.byteImageMem, pilotView.le]
  decide +kernel

theorem as_loaded {y : XSt} {ram : BootByteWalk.Bytes} (h : y.m.mem = word (load pilot ram)) :
    loadedSt pilot y ram = y := by
  rcases y with ⟨m, cf, zf, df⟩
  simp only at h
  simp only [loadedSt, ← h]

/-! ## Translations from the loaded paging root

The handler runs at CPL 0 under A's CR3 (`jobCR3 pilot .a`, checked against
`[rbx+8]` at 0x100278). With no paging-structure-cache entries for that PCID,
the hardware walk of each of the four addresses on the loaded image reaches the
supervisor, writable, non-global 2 MiB leaf at 0x105000 whose frame is the
identity. A miss on each address therefore fills exactly the `Hit` entry. -/

def inD (a : Nat) : Bool := decide (0x101000 ≤ a ∧ a + 8 ≤ 0x117000)

/-- Every table word the walk reads lies in the file-backed data range. -/
def okL (va : Nat) : Nat → Nat → (Nat → Nat) → Bool
  | l, b, mem =>
    let a := b + X86.idx va l
    let e := mem a
    inD a && (if X86.present e then
      match l with
      | 0 => true
      | l + 1 => if (l + 1 = 1 ∨ l + 1 = 2) ∧ X86.psBit e then true
        else okL va l (X86.nextBase e) (X86.upd mem a (X86.setA e))
     else true)

theorem walkL_congr (va : Nat) : ∀ (l b : Nat) (w u x : Bool) (m m' : Nat → Nat),
    (∀ a, inD a = true → m a = m' a) → okL va l b m' = true →
    (X86.walkL va l b w u x m).1 = (X86.walkL va l b w u x m').1
  | l, b, w, u, x, m, m', agree, ok => by
    unfold okL at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨inA, rest⟩ := ok
    have ea := agree _ inA
    rw [X86.walkL, X86.walkL]
    simp only [ea]
    split
    · rename_i pres
      simp only [pres, ite_true] at rest
      cases l with
      | zero => rfl
      | succ l =>
        dsimp only
        split
        · rfl
        · rename_i lg
          simp only [lg, ite_false] at rest
          exact walkL_congr va l _ _ _ _ _ _
            (fun a' ha' => by unfold X86.upd; split <;> simp_all) rest
    · rfl

def img : Nat → Nat := BootCacheWalk.byteImageMem pilot

theorem loaded_agree (ram : BootByteWalk.Bytes) (a : Nat) (h : inD a = true) :
    word (load pilot ram) a = img a := by
  simp only [inD, decide_eq_true_eq] at h
  exact ServicePilotLoadedRun.cold ServicePilotLoadedRun.pilot_segments ram a h.1 h.2

def rootA : Nat := 0x103000

theorem rootA_eq : Sys.KBootPages.jobCR3 pilot .a / 4096 * 4096 = rootA ∧
    Sys.KBootPages.jobCR3 pilot .a % 4096 = 0 := by
  have h := ServicePilotWitnessElf.pilot_pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_cons, List.all_nil,
    beq_iff_eq] at h
  rw [h.2.1]; unfold rootA; decide

/-- The supervisor 2 MiB leaf over the four addresses. -/
def leaf (va : Nat) : X86.Leaf := ⟨va / 4096 * 4096, true, false, false, 0x105000, false, 0⟩

def same (L L' : X86.Leaf) : Bool :=
  L.frame == L'.frame && L.w == L'.w && L.u == L'.u && L.g == L'.g && L.addr == L'.addr &&
    L.nx == L'.nx && L.pk == L'.pk

theorem same_eq {L L' : X86.Leaf} (h : same L L' = true) : L = L' := by
  cases L; cases L'; simp_all [same]

theorem walk_img (va : Nat) (h : va ∈ [stack false, 8*slot false, 8*slot true, 8*result, 0x117000]) :
    okL va 3 rootA img = true ∧ (X86.walkL va 3 rootA true true false img).1 = some (leaf va) := by
  suffices okL va 3 rootA img = true ∧
      ((X86.walkL va 3 rootA true true false img).1.map (same · (leaf va))).getD false = true by
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    revert h2; cases (X86.walkL va 3 rootA true true false img).1 <;> simp
    exact same_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have e : img = fun a => Sys.KBootPages.le pilot (8192 + (a - 257*4096)) 8 := rfl
  rw [e]; unfold rootA
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [pilotView.le] <;> decide +kernel

def addrs : List Nat := [stack false, 8*slot false, 8*slot true, 8*result, 0x117000]

/-- A CPL 0 state under A's root, agreeing with the image on the data range,
with no paging-structure-cache entries for its PCID (e.g. after the flushing
MOV CR3 that installed it). -/
structure Walkable (s : X86.MSt) : Prop where
  mem : ∀ a, inD a = true → s.mem a = img a
  cr3 : s.cr3 = Sys.KBootPages.jobCR3 pilot .a
  cpl : s.cpl ≠ 3
  psc : ∀ k key, s.psc (X86.pcid s) k key = none

theorem walkable_loaded {s : X86.MSt} {ram : BootByteWalk.Bytes}
    (mem : s.mem = word (load pilot ram)) (cr3 : s.cr3 = Sys.KBootPages.jobCR3 pilot .a)
    (cpl : s.cpl ≠ 3) (psc : ∀ k key, s.psc (X86.pcid s) k key = none) : Walkable s :=
  ⟨fun a h => by rw [mem]; exact loaded_agree ram a h, cr3, cpl, psc⟩

theorem walkFrom_eq {s : X86.MSt} (w : Walkable s) {va : Nat} (hva : va ∈ addrs) :
    (X86.walkFrom s va).1 = some (leaf va) := by
  obtain ⟨ok, walk⟩ := walk_img va hva
  have root : X86.root s = rootA := by rw [X86.root, w.cr3]; exact rootA_eq.1
  simp only [X86.walkFrom, X86.start, w.psc, root]
  rw [walkL_congr va 3 rootA true true false s.mem img w.mem ok]
  exact walk

/-- Translate `va` by a miss, keeping only the TLB fill. -/
def fill (s : X86.MSt) (va : Nat) (wr : Bool) : X86.MSt := { s with tlb := (X86.xmiss s va wr).2.1 }

theorem fill_walkable {s : X86.MSt} (w : Walkable s) (va : Nat) (wr : Bool) :
    Walkable (fill s va wr) := ⟨w.mem, w.cr3, w.cpl, w.psc⟩

private theorem leaf_bits {va : Nat} (hva : va ∈ addrs) (d : Bool) :
    va < X86.KBASE ∧ X86.wBit (X86.enc (leaf va) d) = true ∧
    X86.uBit (X86.enc (leaf va) d) = false ∧ X86.pkOf (X86.enc (leaf va) d) = 0 ∧
    X86.dBit (X86.enc (leaf va) d) = d ∧ X86.fr (X86.enc (leaf va) d) + va % 4096 = va := by
  simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hva
  rcases hva with rfl | rfl | rfl | rfl | rfl <;> cases d <;> decide

private theorem allowed_sup {s : X86.MSt} (cpl : s.cpl ≠ 3) (wr : Bool) :
    X86.allowed s wr true false 0 = true := by
  simp [X86.allowed, cpl]

theorem fill_hit {s : X86.MSt} (w : Walkable s) {va : Nat} (hva : va ∈ addrs) {wr w' : Bool}
    (hw : w' = true → wr = true) : Hit (fill s va wr) va w' := by
  have walk := walkFrom_eq w hva
  generalize hd : (wr || X86.dBit ((X86.walkFrom s va).2.2 (leaf va).addr)) = d
  obtain ⟨lo, wb, ub, pk, db, fr⟩ := leaf_bits hva d
  refine ⟨lo, X86.enc (leaf va) d, ?_, ?_, ?_, fr⟩
  · simp only [fill, X86.xmiss, walk, X86.pcid]
    rw [show (leaf va).w = true from rfl, show (leaf va).u = false from rfl,
      show (leaf va).pk = 0 from rfl, allowed_sup w.cpl]
    simp only [show (leaf va).g = false from rfl, Bool.false_eq_true, ite_false, X86.look, and_self,
      ite_true, hd]
  · rw [db, ← hd]; cases w' <;> simp_all
  · rw [wb, ub, pk]; exact allowed_sup w.cpl w'

theorem fill_keep {s : X86.MSt} {a va : Nat} {w wr : Bool} (h : Hit s a w)
    (ne : X86.vpn a ≠ X86.vpn va) : Hit (fill s va wr) a w := by
  obtain ⟨lo, f, look, rest⟩ := h
  refine ⟨lo, f, ?_, rest⟩
  have : X86.look (X86.xmiss s va wr).2.1 (X86.pcid s) (X86.vpn a) =
      X86.look s.tlb (X86.pcid s) (X86.vpn a) := by
    unfold X86.xmiss
    generalize X86.walkFrom s va = r
    rcases r with ⟨_ | L, n, m⟩
    · rfl
    · dsimp only
      split
      · simp only [X86.look, ne, and_false, ite_false]
      · rfl
  exact this.trans look

/-- A read miss on the handler comparison word 0x117000 under A's root gives
the read `Hit` premise of `ServicePilotEarlyPath.Pre`. -/
theorem handler_hit {s : X86.MSt} (w : Walkable s) : Hit (fill s 0x117000 false) 0x117000 false :=
  fill_hit w (by simp [addrs]) (fun h => by cases h)

/-! ## Tenant B handler page -/

def rootB : Nat := 0x10d000

/-- B's supervisor leaf over 0x117000 (table entry in B's directory). -/
def leafB : X86.Leaf := ⟨0x117000, true, false, false, 0x10f000, false, 0⟩

theorem rootB_eq : Sys.KBootPages.jobCR3 pilot .b / 4096 * 4096 = rootB := by
  have h := ServicePilotWitnessElf.pilot_pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_cons, List.all_nil,
    beq_iff_eq] at h
  rw [h.2.2.1]; unfold rootB; decide

theorem walk_imgB : okL 0x117000 3 rootB img = true ∧
    (X86.walkL 0x117000 3 rootB true true false img).1 = some leafB := by
  suffices okL 0x117000 3 rootB img = true ∧
      ((X86.walkL 0x117000 3 rootB true true false img).1.map (same · leafB)).getD false = true by
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    revert h2; cases (X86.walkL 0x117000 3 rootB true true false img).1 <;> simp
    exact same_eq
  have e : img = fun a => Sys.KBootPages.le pilot (8192 + (a - 257*4096)) 8 := rfl
  rw [e]; unfold rootB
  simp only [pilotView.le]; decide +kernel

/-- `Walkable` with tenant B's root. -/
structure WalkableB (s : X86.MSt) : Prop where
  mem : ∀ a, inD a = true → s.mem a = img a
  cr3 : s.cr3 = Sys.KBootPages.jobCR3 pilot .b
  cpl : s.cpl ≠ 3
  psc : ∀ k key, s.psc (X86.pcid s) k key = none

theorem handler_hitB {s : X86.MSt} (w : WalkableB s) :
    Hit (fill s 0x117000 false) 0x117000 false := by
  obtain ⟨ok, walk⟩ := walk_imgB
  have root : X86.root s = rootB := by rw [X86.root, w.cr3]; exact rootB_eq
  have wf : (X86.walkFrom s 0x117000).1 = some leafB := by
    simp only [X86.walkFrom, X86.start, w.psc, root]
    rw [walkL_congr _ 3 rootB true true false s.mem img w.mem ok]
    exact walk
  generalize hd : (false || X86.dBit ((X86.walkFrom s 0x117000).2.2 leafB.addr)) = d
  have lo : (0x117000 : Nat) < X86.KBASE := by decide
  have wb : X86.wBit (X86.enc leafB d) = true := by cases d <;> decide
  have ub : X86.uBit (X86.enc leafB d) = false := by cases d <;> decide
  have pk : X86.pkOf (X86.enc leafB d) = 0 := by cases d <;> decide
  have fr : X86.fr (X86.enc leafB d) + 0x117000 % 4096 = 0x117000 := by cases d <;> decide
  refine ⟨lo, X86.enc leafB d, ?_, ?_, ?_, fr⟩
  · simp only [fill, X86.xmiss, wf, X86.pcid]
    rw [show leafB.w = true from rfl, show leafB.u = false from rfl,
      show leafB.pk = 0 from rfl, allowed_sup w.cpl]
    simp only [show leafB.g = false from rfl, Bool.false_eq_true, ite_false, X86.look,
      and_self, ite_true, hd]
  · simp
  · rw [wb, ub, pk]; exact allowed_sup w.cpl false


/-! ## Tenant B call-site pages -/

def addrsB : List Nat := [stack true, 8*slot false, 8*slot true, 8*result, 0x117000]

def leafB' (va : Nat) : X86.Leaf := ⟨va / 4096 * 4096, true, false, false, 0x10f000, false, 0⟩

theorem walk_imgB' (va : Nat) (h : va ∈ addrsB) :
    okL va 3 rootB img = true ∧ (X86.walkL va 3 rootB true true false img).1 = some (leafB' va) := by
  suffices okL va 3 rootB img = true ∧
      ((X86.walkL va 3 rootB true true false img).1.map (same · (leafB' va))).getD false = true by
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    revert h2; cases (X86.walkL va 3 rootB true true false img).1 <;> simp
    exact same_eq
  simp only [addrsB, List.mem_cons, List.not_mem_nil, or_false] at h
  have e : img = fun a => Sys.KBootPages.le pilot (8192 + (a - 257*4096)) 8 := rfl
  rw [e]; unfold rootB
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [pilotView.le] <;> decide +kernel

private theorem leaf_bitsB {va : Nat} (hva : va ∈ addrsB) (d : Bool) :
    va < X86.KBASE ∧ X86.wBit (X86.enc (leafB' va) d) = true ∧
    X86.uBit (X86.enc (leafB' va) d) = false ∧ X86.pkOf (X86.enc (leafB' va) d) = 0 ∧
    X86.dBit (X86.enc (leafB' va) d) = d ∧ X86.fr (X86.enc (leafB' va) d) + va % 4096 = va := by
  simp only [addrsB, List.mem_cons, List.not_mem_nil, or_false] at hva
  rcases hva with rfl | rfl | rfl | rfl | rfl <;> cases d <;> decide

theorem fill_walkableB {s : X86.MSt} (w : WalkableB s) (va : Nat) (wr : Bool) :
    WalkableB (fill s va wr) := ⟨w.mem, w.cr3, w.cpl, w.psc⟩

/-- Any read or write miss on B's stack, either slot, `next` or the handler
word under B's loaded root yields a supervisor `Hit` (no user bit). -/
theorem fill_hitB {s : X86.MSt} (w : WalkableB s) {va : Nat} (hva : va ∈ addrsB) {wr w' : Bool}
    (hw : w' = true → wr = true) : Hit (fill s va wr) va w' := by
  obtain ⟨ok, walk0⟩ := walk_imgB' va hva
  have root : X86.root s = rootB := by rw [X86.root, w.cr3]; exact rootB_eq
  have walk : (X86.walkFrom s va).1 = some (leafB' va) := by
    simp only [X86.walkFrom, X86.start, w.psc, root]
    rw [walkL_congr va 3 rootB true true false s.mem img w.mem ok]
    exact walk0
  generalize hd : (wr || X86.dBit ((X86.walkFrom s va).2.2 (leafB' va).addr)) = d
  obtain ⟨lo, wb, ub, pk, db, fr⟩ := leaf_bitsB hva d
  refine ⟨lo, X86.enc (leafB' va) d, ?_, ?_, ?_, fr⟩
  · simp only [fill, X86.xmiss, walk, X86.pcid]
    rw [show (leafB' va).w = true from rfl, show (leafB' va).u = false from rfl,
      show (leafB' va).pk = 0 from rfl, allowed_sup w.cpl]
    simp only [show (leafB' va).g = false from rfl, Bool.false_eq_true, ite_false, X86.look,
      and_self, ite_true, hd]
  · rw [db, ← hd]; cases w' <;> simp_all
  · rw [wb, ub, pk]; exact allowed_sup w.cpl w'

/-- Misses on the stack page (write), A's slot (write), B's slot (read) and
`next` (write), in that order. -/
def filled (s : X86.MSt) : X86.MSt :=
  fill (fill (fill (fill s (stack false) true) (8*slot false) true) (8*slot true) false)
    (8*result) true

/-- All `BootCallSite.Ready` translations hold after the four walks. -/
theorem filled_hits {s : X86.MSt} (w : Walkable s) : Hits (filled s) := by
  have w1 := fill_walkable w (stack false) true
  have w2 := fill_walkable w1 (8*slot false) true
  have w3 := fill_walkable w2 (8*slot true) false
  have a1 : stack false ∈ addrs := by simp [addrs]
  have a2 : 8*slot false ∈ addrs := by simp [addrs]
  have a3 : 8*slot true ∈ addrs := by simp [addrs]
  have a4 : 8*result ∈ addrs := by simp [addrs]
  refine ⟨fun w' => ?_, ?_, ?_, fun w' => ?_⟩
  · exact fill_keep (fill_keep (fill_keep (fill_hit w a1 (wr := true) (fun _ => rfl))
      (by decide)) (by decide)) (by decide)
  · exact fill_keep (fill_keep (fill_hit w1 a2 (wr := true) (fun _ => rfl))
      (by decide)) (by decide)
  · exact fill_keep (fill_hit w2 a3 (wr := false) (fun h => by cases h)) (by decide)
  · exact fill_hit w3 a4 (wr := true) (fun _ => rfl)


/-- Tenant B's analogue of `Hits`: own stack page, own slot written, A's slot read,
`next` read/written. -/
structure HitsB (m : X86.MSt) : Prop where
  page : ∀ w, Hit m (stack true) w
  cur : Hit m (8*slot true) true
  other : Hit m (8*slot false) false
  dest : ∀ w, Hit m (8*result) w

/-- Misses on B's stack page (write), B's slot (write), A's slot (read) and
`next` (write), in that order. -/
def filledB (s : X86.MSt) : X86.MSt :=
  fill (fill (fill (fill s (stack true) true) (8*slot true) true) (8*slot false) false)
    (8*result) true

theorem filledB_hits {s : X86.MSt} (w : WalkableB s) : HitsB (filledB s) := by
  have w1 := fill_walkableB w (stack true) true
  have w2 := fill_walkableB w1 (8*slot true) true
  have w3 := fill_walkableB w2 (8*slot false) false
  have a1 : stack true ∈ addrsB := by simp [addrsB]
  have a2 : 8*slot true ∈ addrsB := by simp [addrsB]
  have a3 : 8*slot false ∈ addrsB := by simp [addrsB]
  have a4 : 8*result ∈ addrsB := by simp [addrsB]
  refine ⟨fun w' => ?_, ?_, ?_, fun w' => ?_⟩
  · exact fill_keep (fill_keep (fill_keep (fill_hitB w a1 (wr := true) (fun _ => rfl))
      (by decide)) (by decide)) (by decide)
  · exact fill_keep (fill_keep (fill_hitB w1 a2 (wr := true) (fun _ => rfl))
      (by decide)) (by decide)
  · exact fill_keep (fill_hitB w2 a3 (wr := false) (fun h => by cases h)) (by decide)
  · exact fill_hitB w3 a4 (wr := true) (fun _ => rfl)

/-! ## Composition with `ServicePilotSiteRun.run` -/

/-- Loaded-memory entry: the `peer` word comes from the image. -/
theorem entry_loaded {y : XSt} {ram : BootByteWalk.Bytes} (rbx : y.r 3 = token false)
    (sp : y.r RSP = y.r 3 + 0x3f50) (df : y.df = false) (mem : y.m.mem = word (load pilot ram))
    (hits : Hits y.m) : Entry y :=
  ⟨rbx, sp, df, by rw [mem, rbx]; exact peer_loaded ram, hits⟩

theorem setup_mem {y : XSt} (e : Entry y) : (runPre setup y).m.mem = y.m.mem :=
  (setup_run e).2.2.2.2.2.2.1

/-- A path (`keep = false`): setup at 0x100307, then the site, dispatcher,
publish and B restore. -/
theorem run_drop {y : XSt} {ram : BootByteWalk.Bytes} (rbx : y.r 3 = token false)
    (sp : y.r RSP = y.r 3 + 0x3f50) (df : y.df = false) (mem : y.m.mem = word (load pilot ram))
    (hits : Hits y.m)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : ServicePilotSlot17.Resume q) :
    let x0 := runPre setup y
    let s := BootCallSite.issue ServicePilotPublishB.pilotSite (loadedSt pilot x0 ram)
    let raw := (ServicePilotTenantB.buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, ServicePilotTenantB.pathT pilot
          ((BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro x0
  have e := entry_loaded rbx sp df mem hits
  have h : BootCallSite.Ready (loadedSt pilot x0 ram) false false := by
    rw [as_loaded ((setup_mem e).trans mem)]; exact ready_drop e
  exact ServicePilotSiteRun.run h x ram' q small res

/-- Yield path (`keep = true`): setup at 0x100295, flag-only compares, then
0x1002fa..0x100300 with the JNE taken to the site. -/
theorem run_keep {y z : XSt} {ram : BootByteWalk.Bytes} (rbx : y.r 3 = token false)
    (sp : y.r RSP = y.r 3 + 0x3f50) (df : y.df = false) (mem : y.m.mem = word (load pilot ram))
    (hits : Hits y.m) (flags : FlagsOnly (runPre setup y) z)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : ServicePilotSlot17.Resume q) :
    let x0 := runPre yieldTail z
    x0.zf = false ∧ (let s := BootCallSite.issue ServicePilotPublishB.pilotSite (loadedSt pilot x0 ram)
    let raw := (ServicePilotTenantB.buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, ServicePilotTenantB.pathT pilot
          ((BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3) := by
  intro x0
  have e := entry_loaded rbx sp df mem hits
  obtain ⟨r, zf, m⟩ := yield_run e flags
  have h : BootCallSite.Ready (loadedSt pilot x0 ram) false true := by
    rw [as_loaded (m.trans mem)]; exact r
  exact ⟨zf, ServicePilotSiteRun.run h x ram' q small res⟩

/-- `run_drop` with the TLB obtained by the four hardware walks on the loaded
A root instead of assumed hits. -/
theorem run_drop_walked {y : XSt} {ram : BootByteWalk.Bytes} (rbx : y.r 3 = token false)
    (sp : y.r RSP = y.r 3 + 0x3f50) (df : y.df = false) (mem : y.m.mem = word (load pilot ram))
    (cr3 : y.m.cr3 = Sys.KBootPages.jobCR3 pilot .a) (cpl : y.m.cpl ≠ 3)
    (psc : ∀ k key, y.m.psc (X86.pcid y.m) k key = none)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : ServicePilotSlot17.Resume q) :
    let x0 := runPre setup {y with m := filled y.m}
    let s := BootCallSite.issue ServicePilotPublishB.pilotSite (loadedSt pilot x0 ram)
    let raw := (ServicePilotTenantB.buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, ServicePilotTenantB.pathT pilot
          ((BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 :=
  run_drop (y := {y with m := filled y.m}) rbx sp df mem
    (filled_hits (walkable_loaded mem cr3 cpl psc)) x ram' q small res


/-- `run_keep` with the TLB obtained by the four hardware walks on the loaded
A root instead of assumed hits. -/
theorem run_keep_walked {y z : XSt} {ram : BootByteWalk.Bytes} (rbx : y.r 3 = token false)
    (sp : y.r RSP = y.r 3 + 0x3f50) (df : y.df = false) (mem : y.m.mem = word (load pilot ram))
    (cr3 : y.m.cr3 = Sys.KBootPages.jobCR3 pilot .a) (cpl : y.m.cpl ≠ 3)
    (psc : ∀ k key, y.m.psc (X86.pcid y.m) k key = none)
    (flags : FlagsOnly (runPre setup {y with m := filled y.m}) z)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : ServicePilotSlot17.Resume q) :
    let x0 := runPre yieldTail z
    x0.zf = false ∧ (let s := BootCallSite.issue ServicePilotPublishB.pilotSite (loadedSt pilot x0 ram)
    let raw := (ServicePilotTenantB.buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, ServicePilotTenantB.pathT pilot
          ((BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3) :=
  run_keep (y := {y with m := filled y.m}) rbx sp df mem
    (filled_hits (walkable_loaded mem cr3 cpl psc)) flags x ram' q small res

end FormLang.Architecture.ServicePilotCallerReady
