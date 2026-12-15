import FormLang.Architecture.BootCallSite
import FormLang.Architecture.BootByteWalk

/-! Cold supervisor translation witness for an admitted paired image.
The initial X86 state uses the first job's CR3. All dispatcher addresses
are in its first 2 MiB identity leaf, so the only table indices read are
zero (byte and model offsets coincide). Warm-up issues translation requests,
not data stores. This is a possible cache preparation, not loader execution. -/
namespace FormLang.Architecture.BootImageEntry
open Backend.X64 Backend.X64.Dispatch X86 BootNativeExecution BootWrapped BootPair
open Sys.KBootPages (Tenant jobCR3)

private def rootA := Sys.KBootPages.root .a * 4096

def cold (b : ByteArray) : X86.MSt where
  reg := fun _ => 0
  mem := BootCacheWalk.byteImageMem b
  cr3 := jobCR3 b .a
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0

private structure Tables (m : Nat → Nat) (warm : Bool) : Prop where
  root : m rootA = rootA+4096+(if warm then 39 else 7)
  middle : m (rootA+4096) = rootA+8192+(if warm then 39 else 7)
  leaf : m (rootA+8192) = if warm then 227 else 131

private theorem loaded {b : ByteArray} (cert : PairedImage.accept b = true) :
    Tables (cold b).mem false ∧ (cold b).cr3 = rootA := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have page := (Bool.and_eq_true_iff.mp ok).1
  have word (l) (hl : l < 3) := (BootCacheWalk.byteImageMem_realizes b .a l (by omega) 0
    (by decide)).trans (Sys.KBootPages.checked page .a l (by omega) 0 (by decide))
  refine ⟨⟨word 0 (by decide),word 1 (by decide),word 2 (by decide)⟩,?_⟩
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  exact ok.2 .a (by simp)

/-- The three updated words for the PML4, PDPT and 2 MiB PDE. -/
private def marked (m : Nat → Nat) := X86.upd
    (X86.upd (X86.upd m rootA (rootA+4096+39)) (rootA+4096) (rootA+8192+39))
    (rootA+8192) 227

private theorem marked_ready (m : Nat → Nat) : Tables (marked m) true := by
  exact ⟨rfl,rfl,rfl⟩

private def leaf (a : Nat) : Leaf :=
  ⟨a / 4096 * 4096,true,false,false,rootA+8192,false,0⟩

private theorem table_walk {m : Nat → Nat} {warm : Bool} (h : Tables m warm) {va : Nat} (lo : va < 2^21) :
    walk m rootA va = (some (leaf va),3,
      X86.upd (X86.upd (X86.upd m rootA (rootA+4096+39)) (rootA+4096) (rootA+8192+39))
        (rootA+8192) (if warm then 227 else 163)) := by
  have i3 : idx va 3 = 0 := by unfold idx; omega
  have i2 : idx va 2 = 0 := by unfold idx; omega
  have i1 : idx va 1 = 0 := by unfold idx; omega
  obtain ⟨r,p,d⟩ := h
  cases warm <;> simp only [Bool.false_eq_true,ite_false,ite_true] at r p d ⊢
  all_goals
    simp only [walk,walkL,i3,i2,i1,Nat.add_zero,r,p,d,
      X86.upd,ite_eq_right (show rootA+4096 ≠ rootA by omega),
      ite_eq_right (show rootA+8192 ≠ rootA by omega),
      ite_eq_right (show rootA+8192 ≠ rootA+4096 by omega),
      Nat.mod_eq_of_lt lo, Bool.false_eq_true, and_false,ite_false,ite_true,true_or,and_true,
      show nextBase (rootA+4096+7) = rootA+4096 by decide,
      show nextBase (rootA+8192+7) = rootA+8192 by decide,
      show nextBase (rootA+4096+39) = rootA+4096 by decide,
      show nextBase (rootA+8192+39) = rootA+8192 by decide,
      show psBit (rootA+4096+7) = false by decide,
      show psBit (rootA+4096+39) = false by decide,
      show psBit (rootA+8192+7) = false by decide,
      show psBit (rootA+8192+39) = false by decide,
      show psBit 131 = true by decide, show psBit 227 = true by decide,
      show 131 % 2^52 / 2^(12+9*(0+1)) = 0 by decide,
      Nat.zero_mul,Nat.zero_add]
    rfl

abbrev Cache := Nat → Nat → Option Nat

/-- Machine fields common to all prepared supervisor projections. -/
def projection (m : Nat → Nat) (tlb : Cache) : X86.MSt where
  mem := m
  cr3 := rootA
  tlb := tlb
  btb := fun _ => none
  reg := fun _ => 0
  specCtrl := 0

private def fill (tlb : Cache) (a : Nat) : Cache := fun q v =>
  if q = 0 ∧ v = vpn a then some (enc (leaf a) true) else tlb q v

/-- On a fresh translation the three table reads end at the supervisor PDE.
Only the first translates a clean page. -/
private theorem request {m : Nat → Nat} {warm : Bool} (h : Tables m warm) (tlb : Cache)
    (a : Nat) (lo : a < 2^21) (empty : look tlb 0 (vpn a) = none) :
    xlate (projection m tlb) a true = (some a,fill tlb a,3,marked m) := by
  have root : X86.root (projection m tlb) = rootA := by change rootA / 4096 * 4096 = rootA; decide
  have pc : pcid (projection m tlb) = 0 := by change rootA % 4096 = 0; decide
  have walk : walkFrom (projection m tlb) a = walk m rootA a := by
    change walk m (X86.root (projection m tlb)) a = _
    rw [root]
  have token : (leaf a).frame + a % 4096 = a := by unfold leaf; dsimp; omega
  have off : hitOk (projection m tlb) a true = false := by
    simp only [hitOk,pc,show (projection m tlb).tlb = tlb by rfl,empty]
  simp only [xlate,ite_eq_right (show ¬ KBASE ≤ a by unfold KBASE; omega),off,
    Bool.false_eq_true,ite_false,xmiss,walk,table_walk h lo,token,
    show allowed (projection m tlb) true (leaf a).w (leaf a).u (leaf a).pk = true by rfl,
    ite_true,Bool.true_or,pc]
  have overwrite (f : Nat → Nat) (p x y : Nat) : X86.upd (X86.upd f p x) p y = X86.upd f p y := by
    funext j; by_cases eq : j = p <;> simp [X86.upd,eq]
  have atLeaf (f : Nat → Nat) (x : Nat) :
      X86.upd f (rootA+8192) x (leaf a).addr = x := ite_eq_left rfl
  rw [atLeaf,show (leaf a).addr = rootA+8192 from rfl,overwrite]
  cases warm <;> rfl

private def addresses := [8*slot false,8*slot true,8*result,stack false,stack true]
private def blank : Cache := fun _ _ => none

private def Valid : Cache → List Nat → Prop
  | _, [] => True
  | tlb, a::as => a < 2^21 ∧ look tlb 0 (vpn a) = none ∧ Valid (fill tlb a) as

private theorem fresh : Valid blank addresses := by
  simp only [addresses,Valid]
  decide +kernel

def prepare (b : ByteArray) : XSt :=
  { m := addresses.foldl (fun s a => BootCacheLive.translated s a true) (cold b) }

private theorem warmed (as : List Nat) (tlb : Cache) (valid : Valid tlb as)
    {m : Nat → Nat} {warm : Bool} (h : Tables m warm) :
    ∃ n, as.foldl (fun s a => BootCacheLive.translated s a true) (projection m tlb) =
      projection n (as.foldl fill tlb) ∧ ∀ a, rootA+8192 < a → n a = m a := by
  induction as generalizing tlb m warm with
  | nil => exact ⟨m,rfl,fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨lo,empty,tail⟩ := valid
    obtain ⟨n,eq,slots⟩ := ih _ tail (marked_ready m)
    have step : BootCacheLive.translated (projection m tlb) a true = projection (marked m) (fill tlb a) := by
      unfold BootCacheLive.translated
      rw [request h tlb a lo empty]; rfl
    refine ⟨n,?_,fun a ha => (slots a ha).trans ?_⟩
    · rw [List.foldl_cons,step]; exact eq
    · simp only [marked,X86.upd,ite_eq_right (show a ≠ rootA+8192 by omega),
        ite_eq_right (show a ≠ rootA+4096 by omega),ite_eq_right (show a ≠ rootA by omega)]

private theorem filled (b : ByteArray) (cert : PairedImage.accept b = true) :
    ∃ n, (prepare b).m = projection n (addresses.foldl fill blank) ∧
      (∀ i, n (8*slot i) = token i) ∧ ∀ a, rootA+8192 < a → n a = (cold b).mem a := by
  obtain ⟨tables,cr⟩ := loaded cert
  obtain ⟨m,eq,slots⟩ := warmed addresses blank fresh tables
  have init := (PairedImage.initialization cert (fun _ => 0)).1
  have coldEq : cold b = projection (cold b).mem blank := by
    change jobCR3 b .a = rootA at cr
    simp only [cold,projection,cr]; rfl
  refine ⟨m,?_,fun i => (slots _ (by cases i <;> decide)).trans (init i),slots⟩
  exact (congrArg (fun s => addresses.foldl (fun t a => BootCacheLive.translated t a true) s) coldEq).trans eq

/-- The five dispatcher translations do not prime either quota page. -/
theorem projected {b : ByteArray} (cert : PairedImage.accept b = true) :
    ∃ m tlb, (prepare b).m = projection m tlb ∧
      X86.look tlb 0 0x400 = none ∧ X86.look tlb 0 0x600 = none := by
  obtain ⟨m,eq,_⟩ := filled b cert
  exact ⟨m,_,eq,by decide,by decide⟩

private def Cached (tlb : Cache) (a : Nat) :=
  look tlb 0 (vpn a) = some (enc (leaf a) true) ∧ a < KBASE ∧
  wBit (enc (leaf a) true) = true ∧ uBit (enc (leaf a) true) = false ∧
  dBit (enc (leaf a) true) = true ∧ fr (enc (leaf a) true) + a % 4096 = a

private theorem hit {tlb a} (cached : Cached tlb a) (m : Nat → Nat) (w : Bool) :
    Low.Hit (projection m tlb) a w := by
  obtain ⟨lookup,lo,write,user,dirty,frame⟩ := cached
  have pc : pcid (projection m tlb) = 0 := by change rootA % 4096 = 0; decide
  refine ⟨lo,enc (leaf a) true,?_,?_,?_,frame⟩
  · rw [pc]; exact lookup
  · simp [dirty]
  · rw [write,user]; cases w <;> rfl

private theorem from_cache {x : XSt} {m : Nat → Nat}
    (eq : x.m = projection m (addresses.foldl fill blank))
    (slots : ∀ i, m (8*slot i) = token i) :
    Concurrent.Init system (Low.view x) ∧ Translation x ∧ ∀ i w, Low.Hit x.m (stack i) w := by
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · intro i; change x.m.mem (8*slot i) = token i; rw [eq]; exact slots i
  · change x.m.reg 15 = 0; rw [eq]; rfl
  · intro i w; rw [eq]; apply hit; cases i <;> unfold Cached <;> decide +kernel
  · rw [eq]; apply hit; unfold Cached; decide +kernel
  · intro i w; rw [eq]; apply hit; cases i <;> unfold Cached <;> decide +kernel

theorem admitted {b : ByteArray} (cert : PairedImage.accept b = true) :
    Concurrent.Init system (Low.view (prepare b)) ∧ Translation (prepare b) ∧
    ∀ i w, Low.Hit (prepare b).m (stack i) w := by
  obtain ⟨m,eq,slots,_⟩ := filled b cert
  exact from_cache (x := prepare b) (m := m) eq slots

/-- The warmup does not synthesize the peer pointer or CR3 comparison
operand. Both come directly from the admitted first job record. -/
theorem metadata {b : ByteArray} (cert : PairedImage.accept b = true) :
    (prepare b).m.mem (token false+8) = (prepare b).m.cr3 ∧
    (prepare b).m.mem (token false+16) = token true ∧
    Low.Hit (prepare b).m (8*result) false := by
  obtain ⟨m,eq,_,unchanged⟩ := filled b cert
  rw [eq]
  refine ⟨?_,?_,hit (by unfold Cached; decide +kernel) m false⟩
  · exact (unchanged _ (by decide)).trans (loaded cert).2
  · exact (unchanged _ (by decide)).trans ((PairedImage.initialization cert (fun _ => 0)).2 false)

/-- Image-to-history existence for this explicit supervisor cache policy.
The same admitted bytes supply the return site and native dispatcher. The
inter-call rely remains the two-slot contract, not a proof of the trap driver. -/
theorem histories {b : ByteArray} (cert : PairedImage.accept b = true) (keep : Nat → Bool)
    (fuel : Nat) (gp : Nat → Nat) :
    BootCallSite.decode (b.extract 0x1310 0x1337) = some BootCallSite.service ∧
    b.extract 0x1640 (0x1640 + Dispatch.expected.length) = ⟨Dispatch.expected.toArray⟩ ∧
    (count (prepare b) keep fuel < fuel ↔
      ∃ n m, n < m ∧ m+1 < fuel ∧ keep n = false ∧ keep m = false) ∧
    ∃ w : Calls (count (prepare b) keep fuel), w.keep = keep ∧
      ∀ n, n < count (prepare b) keep fuel →
        (w.before n).m.mem = (input (prepare b) keep n).m.mem ∧
        (w.before n).r GP = gp n ∧ w.rip n = UInt64.ofNat BootCallSite.service.callee ∧
        (Low.view (w.after n)).mem result = (Low.view (output (prepare b) keep n)).mem result ∧
        w.retired n = (w.cost n).get .instr + 17 ∧
        ((Low.view (w.after n)).mem result = 0 ↔
          ∀ i, (Low.view (w.after n)).mem (slot i) = 0) := by
  obtain ⟨init,tr,pages⟩ := admitted cert
  have df : (prepare b).df = false := rfl
  generalize prepare b = x at init tr pages df ⊢
  obtain ⟨w,_,kw,inputs,outputs⟩ := realize init tr df pages keep fuel gp
    (fun _ => UInt64.ofNat BootCallSite.service.callee)
  exact ⟨(BootCallSite.linked cert).1,(PairedImage.dispatch_site cert).2,
    stopped x keep fuel init tr,w,kw,fun n hn =>
      ⟨(inputs n).1,(inputs n).2.1,(inputs n).2.2,(outputs n hn).2,
        (w.refines n hn).2.2.1,w.terminal n hn⟩⟩

end FormLang.Architecture.BootImageEntry
