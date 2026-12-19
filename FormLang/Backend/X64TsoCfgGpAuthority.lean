import FormLang.Backend.X64TsoCfgGpAuthoritySource
import FormLang.RuntimeMemory

/-!
Data RAM authority for allocated GP byte prefixes. A decoded MOV and a
nonempty FIFO each select a possible attempt BEFORE choosing a step. The
one grant is supplied by the caller and must stay valid through all foreign
updates and delayed publications. The model does not install mappings, issue
tokens, establish physical coherence or validate instruction fetches.
-/
namespace FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
open Isa Sys.Tso Control.Fence Fenced
open TsoRefine (va)
open Runtime.Memory (Region Attempt Valid)

/-- The token carried via GP is independent of the allocation's current token. -/
structure Grant where
  region : Region
  gpToken : Nat

/-- One stable allocation covers the requested word windows. Initialization
is a conservative lower bound: stores need no old bytes, and the proof never
uses a store or a foreign update to manufacture read authority. -/
def Owns (q : Grant) (g : Nat) (w : Window) : Prop :=
  q.region.live = true ∧ q.gpToken = q.region.token ∧
  q.region.base + q.region.size ≤ W64 ∧ q.region.base ≤ g ∧
  g + 8 * w.reads ≤ q.region.base + q.region.size ∧
  g + 8 * w.writes ≤ q.region.base + q.region.size ∧
  (0 < w.reads → q.region.readable = true) ∧ (0 < w.writes → q.region.writable = true) ∧
  ∀ i < 8 * w.reads, q.region.initialized (g + i)

/-- Executable when the caller supplies decidable byte initialization. This
checks the metadata, not the correspondence of the grant to real hardware. -/
def checkGrant (q : Grant) (g : Nat) (w : Window) [DecidablePred q.region.initialized] : Bool :=
  @decide (Owns q g w) (by unfold Owns; infer_instance)

theorem checkGrant_iff {q g w} [DecidablePred q.region.initialized] :
    checkGrant q g w = true ↔ Owns q g w := by
  unfold checkGrant Owns
  exact decide_eq_true_iff

theorem Owns.fits {q g w} (h : Owns q g w) : w.Fits g := by
  obtain ⟨_,_,limit,_,reads,writes,_⟩ := h
  intro write
  cases write
  · exact Nat.le_trans reads limit
  · exact Nat.le_trans writes limit

/-- Width and natural alignment of the admitted 64-bit MOVs and publications. -/
def word (q : Grant) (write : Bool) (p : Nat) : Attempt :=
  ⟨q.region,q.gpToken,p,8,8,if write then .write else .read⟩

theorem valid_word_iff {q write p} : Valid W64 (word q write p) ↔
    q.region.live = true ∧ q.gpToken = q.region.token ∧
    q.region.base + q.region.size ≤ W64 ∧ p % 8 = 0 ∧
    q.region.base ≤ p ∧ p + 8 ≤ q.region.base + q.region.size ∧
    (if write then q.region.writable = true else
      q.region.readable = true ∧ ∀ i < 8, q.region.initialized (p + i)) := by
  cases write <;> simp [word, Valid]

theorem Owns.valid {q g w p write a} (h : Owns q g w) (aligned : p % 8 = 0)
    (address : p = va g a) (bound : a < w.count write) : Valid W64 (word q write p) := by
  obtain ⟨live,via,limit,base,reads,writes,readable,writable,ready⟩ := h
  subst p
  apply valid_word_iff.mpr
  refine ⟨live,via,limit,aligned,Nat.le_trans base (Nat.le_add_right _ _),?_,?_⟩
  · cases write <;> simp [Window.count] at bound <;> unfold va <;> omega
  · cases write with
    | true => exact writable (Nat.lt_of_le_of_lt (Nat.zero_le a) bound)
    | false =>
      change a < w.reads at bound
      refine ⟨readable (by omega),fun i hi => ?_⟩
      unfold va; rw [Nat.add_assoc]
      exact ready _ (by omega)

/-- Inspect only bytes at the current byte PC and the actual address register.
No permission, success, retirement or next-state test occurs here. The admitted
subset has no other data instructions (`Alloc.Sample.decoded`). -/
def decoded (q : Grant) (bytes : List UInt8) (u : ByteCpu) : Option Attempt :=
  match Fenced.read bytes u.pc with
  | some (.ld _ a,_) => some (word q false (u.regs a))
  | some (.st a _,_) => some (word q true (u.regs a))
  | _ => none

theorem decoded_iff {q bytes u e} : decoded q bytes u = some e ↔
    ∃ write a r n, Fenced.read bytes u.pc = some (mov write a r,n) ∧
      e = word q write (u.regs a) := by
  constructor
  · unfold decoded; split
    · rename_i hit; intro eq; exact ⟨false,_,_,_,hit,(Option.some.inj eq).symm⟩
    · rename_i hit; intro eq; exact ⟨true,_,_,_,hit,(Option.some.inj eq).symm⟩
    · intro eq; contradiction
  · rintro ⟨write,a,r,n,hit,rfl⟩
    unfold decoded; rw [hit]; cases write <;> rfl

/-- Publication is selected from the stored address, not the current scratch
or a new decode. It is possible even at the end of the byte image. -/
def publication (q : Grant) (u : ByteCpu) : Option Attempt :=
  u.buf.head?.map fun e => word q true e.1

def Attempted (q : Grant) (bytes : Nat → List UInt8) (y : ByteMachine) (e : Attempt) : Prop :=
  ∃ j, ∃ hj : j < y.cpus.length,
    decoded q (bytes j) y.cpus[j] = some e ∨ publication q y.cpus[j] = some e

/-- A matching store site and payload in the strictly earlier source prefix,
plus current write authority, for each pending entry, not just the head. -/
def Pending (g : Nat) (q : Grant) (earlier : List Control.Machine) (p v : Nat) : Prop :=
  Stored g earlier p v ∧ Valid W64 (word q true p)

/-- One witness for all CPUs, all candidate attempts and all prefix indices. -/
structure History (g : Nat) (q : Grant) (s : Control.Machine) (bytes : Nat → List UInt8)
    (ss : List Control.Machine) (ys : List ByteMachine) : Prop where
  source : Prefix.Trace SourceStep s ss
  samples : Prefix.Aligned (Sample g bytes) ss ys
  cells : ∀ k y, ys[k]? = some y → Cells (Pending g q (ss.take k)) y
  attempts : ∀ y ∈ ys, ∀ e, Attempted q bytes y e → Valid W64 e

private theorem pending_cells {q g w ss y} (owns : Owns q g w)
    (bounds : ∀ d ∈ ss, ∀ t ∈ d.cpus, InBounds w t) (cells : Cells (Stored g ss) y) :
    Cells (Pending g q ss) y := by
  refine ⟨cells.1,fun u hu => ⟨(cells.2 u hu).1,fun p v queued => ?_⟩⟩
  obtain ⟨span,small,stored⟩ := (cells.2 u hu).2 p v queued
  refine ⟨span,small,stored,?_⟩
  obtain ⟨d,hd,t,ht,b,c,site,addr,_⟩ := stored
  exact owns.valid span.aligned addr (bounds d hd t ht true b c site)

/-- Uniform pre-attempt validity on every finite byte trace, even a prefix
ending at the attempted MOV or before a flush that is never scheduled. -/
theorem certified {q g w s m bytes ys} (images : Images s bytes) (entry : Entry g s m)
    (safe : Safe g s) (confined : Confined w s) (owns : Owns q g w)
    (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ ss, History g q s bytes ss ys := by
  obtain ⟨ss,path,pairs,queued⟩ := Alloc.certified images entry safe run
  have bounds := confined ss path
  have cells : ∀ k y, ys[k]? = some y → Cells (Pending g q (ss.take k)) y :=
    fun k y seen => pending_cells owns (fun d hd => bounds d (List.mem_of_mem_take hd))
      (queued k y seen)
  refine ⟨ss,path,pairs,cells,?_⟩
  rintro y hy e ⟨j,hj,fetch | flush⟩
  · obtain ⟨write,a,r,n,hit,rfl⟩ := decoded_iff.mp fetch
    obtain ⟨d,hd,sample⟩ := pairs.right_mem y hy
    have hs : j < d.cpus.length := sample.observations.2.1.symm ▸ hj
    obtain ⟨b,c,origin⟩ := sample.address j hs hj hit
    exact owns.valid origin.span.aligned origin.effective
      (bounds d hd _ (List.getElem_mem hs) write b c origin.source)
  · obtain ⟨k,seen⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨⟨p,v⟩,head,rfl⟩ := Option.map_eq_some_iff.mp flush
    exact ((cells k y seen).2 _ (List.getElem_mem hj) |>.2 p v
      (List.mem_of_mem_head? head)).2.2.2

/-- Fully checked source specialization. Numeric safety is discharged, not
removed. Byte image admission and the machine entry remain separate obligations. -/
theorem checked {q g w cap s m bytes ys} (images : Images s bytes) (entry : Entry g s m)
    (ok : check w cap s) (owns : Owns q g w) (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys) :
    ∃ ss, History g q s bytes ss ys := by
  obtain ⟨safe,confined⟩ := check_sound entry owns.fits ok
  exact certified images entry safe confined owns run

/-- Direct interface for decidable grants. Both checks run on the source and
entry grant, not on the outcome of the instruction or publication under test. -/
theorem every_attempt {q g w cap s m bytes ys y e} [DecidablePred q.region.initialized]
    (images : Images s bytes) (entry : Entry g s m) (ok : check w cap s)
    (grant : checkGrant q g w) (run : Prefix.Trace (ByteStep bytes)
      (project (compileMachine g (transform (Homes.allocate s)) m)) ys)
    (seen : y ∈ ys) (event : Attempted q bytes y e) : Valid W64 e := by
  obtain ⟨_,h⟩ := checked images entry ok (checkGrant_iff.mp grant) run
  exact h.attempts y seen e event

/-- No successful flush premise. The FIFO head already has provenance and
write authority. Publishing it is one atomic word step with an exact byte frame. -/
theorem History.flush {q g s bytes ss ys k y j p v b} (h : History g q s bytes ss ys)
    (seen : ys[k]? = some y) (hj : j < y.cpus.length) (head : y.cpus[j].buf = (p,v)::b) :
    Stored g (ss.take k) p v ∧ Valid W64 (word q true p) ∧
    ByteLocal (bytes j) y.cpus[j] y.mem {y.cpus[j] with buf := b} (upd y.mem p v) ∧
    byteView (upd y.mem p v) = writeWord (byteView y.mem) p v ∧
    loadWord (byteView (upd y.mem p v)) p = v := by
  obtain ⟨span,small,stored,valid⟩ := ((h.cells k y seen).2 _ (List.getElem_mem hj)).2 p v
    (by rw [head]; exact .head _)
  refine ⟨stored,valid,.flush head,write_word _ _ span.aligned,?_⟩
  rw [load_word span.aligned (by simpa [upd] using small)]; simp [upd]

end FormLang.Backend.X64.TsoCfg.Gp.Alloc.Authority
