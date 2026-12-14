import FormLang.Architecture.BootCacheWalk

/-! Byte memory refinement of X86's paging walk. Each entry is eight consecutive
little-endian bytes. The only walk write sets A in byte zero. As in X86.walkL,
assume sequential, non-interfering walks and the model's present/PS rules.
This does not model loader execution, reserved-bit checks or a subsequent store. -/
namespace FormLang.Architecture.BootByteWalk
open X86 Sys.KBootPages BootCacheWalk BootCacheLive

abbrev Bytes := Nat → UInt8

def readLE (m : Bytes) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (m a).toNat + 256 * readLE m (a+1) n

def word (m : Bytes) (a : Nat) := readLE m a 8

def mark (bit : Nat → Nat) (m : Bytes) (a : Nat) : Bytes :=
  fun j => if j = a then UInt8.ofNat (bit (m a).toNat) else m j

def access := mark setA
def dirty := mark setD

private theorem outside (bit : Nat → Nat) (m : Bytes) (a b n : Nat) (h : a < b ∨ b+n ≤ a) :
    readLE (mark bit m a) b n = readLE m b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih _ (by omega)]
    simp [mark, show b ≠ a by omega]

private theorem accessed_here (m : Bytes) (a : Nat) :
    word (access m a) a = setA (word m a) := by
  unfold word access
  rw [readLE, readLE.eq_2 m a 7, outside _ _ _ _ _ (by omega)]
  simp only [mark, ite_true, UInt8.toNat_ofNat', setA, aBit, decide_eq_true_eq]
  have := (m a).toNat_lt
  split <;> split <;> omega

private theorem dirty_here (m : Bytes) (a : Nat) :
    word (dirty m a) a = setD (word m a) := by
  unfold word dirty
  rw [readLE, readLE.eq_2 m a 7, outside _ _ _ _ _ (by omega)]
  simp only [mark, ite_true, UInt8.toNat_ofNat', setD, dBit, decide_eq_true_eq]
  have := (m a).toNat_lt
  split <;> split <;> omega

/-- Only the 512 table slots per frame participate. No equality of data
accesses through the normalized view is needed or implied. -/
def Models (m : Bytes) (n : Nat → Nat) : Prop :=
  ∀ f i, i < 512 → n (f*4096+i) = word m (f*4096+8*i)

theorem view (m : Bytes) : Models m (tableWordView (word m)) := by
  intro f i hi
  have h : i < 4096 := by omega
  simp [tableWordView, Nat.add_div, Nat.add_mod, Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h, Nat.not_le.mpr h]

private theorem Models.marked (bit : Nat → Nat)
    (here : ∀ m a, word (mark bit m a) a = bit (word m a)) {m : Bytes} {n : Nat → Nat} (h : Models m n)
    (f i : Nat) (hi : i < 512) :
    Models (mark bit m (f*4096+8*i)) (upd n (f*4096+i) (bit (n (f*4096+i)))) := by
  intro g j hj
  unfold upd
  split
  · next eq =>
    have ef : g = f := by omega
    have ei : j = i := by omega
    subst g j
    rw [h _ _ hi, here]
  · rw [h _ _ hj, word, word, outside _ _ _ _ _ (by omega)]

theorem Models.accessed {m : Bytes} {n : Nat → Nat} (h : Models m n)
    (f i : Nat) (hi : i < 512) :
    Models (access m (f*4096+8*i)) (upd n (f*4096+i) (setA (n (f*4096+i)))) :=
  h.marked setA accessed_here f i hi

/-- The selected PT_LOAD byte map, with KBootPages' zero default outside file. -/
def segment (b : ByteArray) : Bytes := fun a => (b[8192 + (a - 257*4096)]?).getD 0

private theorem segment_read (b : ByteArray) (a k : Nat) (ha : 257*4096 ≤ a) :
    readLE (segment b) a k = le b (8192 + (a - 257*4096)) k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [readLE, le, ih _ (by omega), show 8192 + (a+1 - 257*4096) = 8192 + (a - 257*4096) + 1 by omega]
    rfl

theorem segment_realizes (b : ByteArray) : ByteRealizes b (word (segment b)) := by
  intro t l hl i hi
  rw [word, segment_read]
  · exact byteImageMem_realizes b t l hl i hi
  · cases t <;> simp only [Sys.KBootPages.root] <;> omega

/-- As in X86.walkL, but the base and returned leaf address are physical
byte addresses, and the memory is byte-valued even after a walk. -/
def walkBytes (va : Nat) : Nat → Nat → Bool → Bool → Bool → Bytes → Option Leaf × Nat × Bytes
  | 0, b, w, u, x, m =>
    let a := b + 8 * idx va 0
    let e := word m a
    if present e then
      (some ⟨nextBase e, w && wBit e, u && uBit e, gBit e, a, x || xdBit e, pkOf e⟩,
        1, access m a)
    else (none, 1, m)
  | l+1, b, w, u, x, m =>
    let a := b + 8 * idx va (l+1)
    let e := word m a
    if present e then
      let m' := access m a
      let w' := w && wBit e
      let u' := u && uBit e
      let x' := x || xdBit e
      if (l+1 = 1 ∨ l+1 = 2) ∧ psBit e then
        let size := 2 ^ (12 + 9 * (l+1))
        let frame := e % 2^52 / size * size + va % size / 4096 * 4096
        (some ⟨frame, w', u', gBit e, a, x', pkOf e⟩, 1, m')
      else
        let r := walkBytes va l (nextBase e) w' u' x' m'
        (r.1, r.2.1 + 1, r.2.2)
    else (none, 1, m)

def byteLeaf (L : Leaf) : Leaf :=
  { L with addr := L.addr / 4096 * 4096 + 8 * (L.addr % 4096) }

private theorem address (f i : Nat) (hi : i < 512) :
    (f*4096+i) / 4096 * 4096 + 8 * ((f*4096+i) % 4096) = f*4096+8*i := by omega

structure Corresponds (r : Option Leaf × Nat × Bytes)
    (s : Option Leaf × Nat × (Nat → Nat)) : Prop where
  leaf : r.1 = s.1.map byteLeaf
  reads : r.2.1 = s.2.1
  post : Models r.2.2 s.2.2

/-- All levels, including early faults, huge leaves and revisited frames. -/
theorem walk_corresponds (va : Nat) : ∀ l f w u x m n, Models m n →
    Corresponds (walkBytes va l (f*4096) w u x m) (walkL va l (f*4096) w u x n)
  | 0, f, w, u, x, m, n, h => by
    have hi : idx va 0 < 512 := Nat.mod_lt _ (by decide)
    have ha := h.accessed f _ hi
    rw [h _ _ hi] at ha
    rw [walkBytes, walkL, h _ _ hi]
    split
    · exact ⟨by simp only [Option.map, byteLeaf, address f _ hi], rfl, ha⟩
    · exact ⟨rfl, rfl, h⟩
  | l+1, f, w, u, x, m, n, h => by
    have hi : idx va (l+1) < 512 := Nat.mod_lt _ (by decide)
    have ha := h.accessed f _ hi
    rw [h _ _ hi] at ha
    rw [walkBytes, walkL, h _ _ hi]
    split
    · dsimp only
      split
      · exact ⟨by simp only [Option.map, byteLeaf, address f _ hi], rfl, ha⟩
      · constructor
        · exact (walk_corresponds va l _ _ _ _ _ _ ha).leaf
        · exact congrArg Nat.succ (walk_corresponds va l _ _ _ _ _ _ ha).reads
        · exact (walk_corresponds va l _ _ _ _ _ _ ha).post
    · exact ⟨rfl, rfl, h⟩

/-- In particular the four-level walk from CR3, without any cache hypothesis. -/
theorem four_levels (m : Bytes) (cr3 va : Nat) :
    Corresponds (walkBytes va 3 (cr3/4096*4096) true true false m)
      (walk (tableWordView (word m)) (cr3/4096*4096) va) :=
  walk_corresponds va 3 _ _ _ _ _ _ (view m)

private theorem pre_aligned (n : Nat → Nat) (va k : Nat) (p : Nat × Bool × Bool × Bool) :
    ∀ l f w u x, pre n va k l (f*4096) w u x = some p → ∃ g, p.1 = g*4096
  | 0, f, w, u, x, hit => by
    rw [pre] at hit
    split at hit
    · exact ⟨f, congrArg Prod.fst (Option.some.inj hit).symm⟩
    · contradiction
  | l+1, f, w, u, x, hit => by
    rw [pre] at hit
    split at hit
    · exact ⟨f, congrArg Prod.fst (Option.some.inj hit).symm⟩
    · dsimp only at hit
      split at hit
      · exact pre_aligned n va k p l _ _ _ _ hit
      · contradiction

private theorem start_aligned {s : MSt} (psc : PscSound s) (va : Nat) :
    ∃ f, (start s va).2.1 = f*4096 := by
  unfold start
  split
  · next b w u x hit => exact pre_aligned _ _ _ _ 3 _ _ _ _ (psc va 0 _ (by decide) hit)
  · split
    · next b w u x hit => exact pre_aligned _ _ _ _ 3 _ _ _ _ (psc va 1 _ (by decide) hit)
    · split
      · next b w u x hit => exact pre_aligned _ _ _ _ 3 _ _ _ _ (psc va 2 _ (by decide) hit)
      · exact ⟨s.cr3/4096, rfl⟩

def fromCache (m : Bytes) (s : MSt) (va : Nat) :=
  let st := start s va
  walkBytes va st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 m

/-- Same PSC lookup as X86, including arbitrary sound nonempty caches. -/
theorem cache_corresponds {m : Bytes} {s : MSt} (h : Models m s.mem)
    (psc : PscSound s) (va : Nat) : Corresponds (fromCache m s va) (walkFrom s va) := by
  obtain ⟨f, hf⟩ := start_aligned psc va
  simp only [fromCache, walkFrom, hf]
  exact walk_corresponds va _ f _ _ _ _ _ h

/-- Transfer the live cached-walk guarantee directly to byte-addressed leaves. -/
theorem user_image {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Models m s.mem) (live : Live b t s) (psc : PscSound s) (va : Nat) (L : Leaf)
    (hit : (fromCache m s va).1 = some L) (user : L.u = true) : LeafImage t va L := by
  rw [(cache_corresponds h psc va).leaf, Option.map_eq_some_iff] at hit
  obtain ⟨N, hn, rfl⟩ := hit
  have img := walkFrom_image live psc va N hn user
  exact ⟨img.high3, img.high2, img.high1, img.noGlobal, img.key, img.target⟩

/-- Checked segment bytes (`segment_realizes`) or any realization of the same
table slots suffice. The normalized state supplies only the root and PSC here. -/
theorem realized_walk {b : ByteArray} {m : Bytes} (bytes : ByteRealizes b (word m))
    (cert : accept b = true) (t : Tenant) (s : MSt) (cr3 : s.cr3 = jobCR3 b t)
    (model : Models m s.mem) (psc : PscSound s) (va : Nat) (L : Leaf) (wr : Bool)
    (hit : (fromCache m s va).1 = some L)
    (user : L.u = true) (writable : wr = true → L.w = true) :
    Walk b (Sys.KBootPages.root t) (if wr then .write else .read) va
      (L.frame + va % 4096) := by
  have tables : Tables b s.mem := interpreted_tables bytes (fun _ _ _ _ hi => model _ _ hi)
  have live : Live b t s := live_of_job cert tables cr3
  have img := user_image model live psc va L hit user
  simp only [accept, Bool.and_eq_true] at cert
  exact img.walk cert.1 wr writable


private theorem walk_slot (va : Nat) (L : Leaf) : ∀ l f w u x n,
    (walkL va l (f*4096) w u x n).1 = some L → ∃ f i, i < 512 ∧ L.addr = f*4096+i
  | 0, f, _, _, _, _, hit => by
    rw [walkL] at hit
    split at hit
    · cases hit; exact ⟨f,idx va 0,Nat.mod_lt _ (by decide),rfl⟩
    · contradiction
  | l+1, f, _, _, _, _, hit => by
    rw [walkL] at hit
    split at hit
    · dsimp only at hit
      split at hit
      · cases hit; exact ⟨f,idx va (l+1),Nat.mod_lt _ (by decide),rfl⟩
      · exact walk_slot va L l _ _ _ _ _ hit
    · contradiction

private theorem leaf_word {s : MSt} {m : Bytes} {va : Nat} {L : Leaf}
    (psc : PscSound s) (hit : (walkFrom s va).1 = some L)
    (h : Models m (walkFrom s va).2.2) :
    word m (byteLeaf L).addr = (walkFrom s va).2.2 L.addr ∧
    Models (dirty m (byteLeaf L).addr)
      (upd (walkFrom s va).2.2 L.addr (setD ((walkFrom s va).2.2 L.addr))) := by
  obtain ⟨f,hf⟩ := start_aligned psc va
  simp only [walkFrom, hf] at hit
  obtain ⟨g,i,hi,eq⟩ := walk_slot va L _ f _ _ _ _ hit
  simp only [byteLeaf,eq,address g i hi]
  exact ⟨(h g i hi).symm, h.marked setD dirty_here g i hi⟩

abbrev Result (M : Type) := Option Nat × (Nat → Nat → Option Nat) × Nat × M

/-- TLB refill reads D from the walked byte entry. A permission fault retains
walk A updates but neither fills the TLB nor writes D. -/
def miss (m : Bytes) (s : MSt) (va : Nat) (wr : Bool) : Result Bytes :=
  let r := fromCache m s va
  match r.1 with
  | none => (none, s.tlb, r.2.1, r.2.2)
  | some L =>
    if allowed s wr L.w L.u L.pk then
      (some (L.frame + va % 4096),
        fun q v => if q = (if L.g then GTAG else pcid s) ∧ v = vpn va
          then some (enc L (wr || dBit (word r.2.2 L.addr))) else s.tlb q v,
        r.2.1, if wr then dirty r.2.2 L.addr else r.2.2)
    else (none, s.tlb, r.2.1, r.2.2)

structure Agrees (a : Result Bytes) (b : Result (Nat → Nat)) : Prop where
  pa : a.1 = b.1
  tlb : a.2.1 = b.2.1
  reads : a.2.2.1 = b.2.2.1
  post : Models a.2.2.2 b.2.2.2

theorem miss_agrees {m : Bytes} {s : MSt} (h : Models m s.mem)
    (psc : PscSound s) (va : Nat) (wr : Bool) : Agrees (miss m s va wr) (xmiss s va wr) := by
  obtain ⟨leaf,reads,post⟩ := cache_corresponds h psc va
  simp only [miss, xmiss, leaf, reads]
  cases hit : (walkFrom s va).1 with
  | none => exact ⟨rfl,rfl,rfl,post⟩
  | some L =>
    obtain ⟨eq,hd⟩ := leaf_word psc hit post
    simp only [Option.map,eq]
    by_cases ok : allowed s wr L.w L.u L.pk = true
    · simp only [byteLeaf,ok,ite_true,enc]
      refine ⟨rfl,rfl,rfl,?_⟩
      cases wr
      · simpa only [Bool.false_eq_true,ite_false] using post
      · simpa only [byteLeaf,ite_true] using hd
    · simp only [byteLeaf,ok]
      exact ⟨rfl,rfl,rfl,post⟩

/-- Direct mapping (supervisor-only: faults at CPL 3) and usable hits never consult
table memory. -/
def translate (m : Bytes) (s : MSt) (va : Nat) (wr : Bool) : Result Bytes :=
  if KBASE ≤ va then (if s.cpl = 3 then none else some (va-KBASE),s.tlb,0,m) else
  if hitOk s va wr then
    let v := (look s.tlb (pcid s) (vpn va)).getD 0
    ((if allowed s wr (wBit v) (uBit v) (pkOf v) then some (fr v + va % 4096) else none),
      s.tlb, 0, m)
  else miss m s va wr

theorem translate_agrees {m : Bytes} {s : MSt} (h : Models m s.mem)
    (psc : PscSound s) (va : Nat) (wr : Bool) : Agrees (translate m s va wr) (xlate s va wr) := by
  unfold translate xlate
  split
  · exact ⟨rfl,rfl,rfl,h⟩
  split
  · exact ⟨rfl,rfl,rfl,h⟩
  exact miss_agrees h psc va wr

theorem no_cross {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant} {va p : Nat} {wr : Bool}
    (h : Models m s.mem) (ready : Ready b t s) (low : va < KBASE)
    (success : (translate m s va wr).1 = some p) : ¬ privateByte (peer t) p :=
  xlate_no_cross ready.live ready.psc ready.tlb ready.user low
    ((translate_agrees h ready.psc va wr).pa.symm.trans success)


/-- Translation-only histories. The normalized state is a proof witness for
PSC fills and permissions. No data write or context switch is implicit. -/
structure Coupled (b : ByteArray) (t : Tenant) (m : Bytes) (s : MSt) : Prop where
  model : Models m s.mem
  ready : Ready b t s

def cold (b : ByteArray) (t : Tenant) : MSt :=
  { initial b t with mem := tableWordView (word (segment b)) }

theorem coupled_cold {b : ByteArray} (cert : accept b = true) (t : Tenant) :
    Coupled b t (segment b) (cold b t) := by
  refine ⟨view (segment b), ?_, ?_, ?_, rfl⟩
  · apply live_of_job cert
    · change Tables b (tableWordView (word (segment b)))
      exact interpreted_table_view (raw := word (segment b)) (segment_realizes b)
    · rfl
  · apply pscSound_cold; intro k key; rfl
  · constructor <;> intro v e he <;> cases he

def advance (s : MSt) (va : Nat) (wr : Bool) : MSt :=
  { translated s va wr with psc := fillPsc s va }

theorem Coupled.next {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) (va : Nat) (wr : Bool) :
    Coupled b t (translate m s va wr).2.2.2 (advance s va wr) := by
  have r := h.ready
  have live := live_translate r.live va wr
  have tlb := xlate_safe r.live r.psc r.tlb r.user va wr
  exact ⟨(translate_agrees h.model r.psc va wr).post,
    ⟨live.certified,live.tables,live.activeRoot⟩, pscSound_translate_fill r.psc va wr,
    ⟨tlb.globals,tlb.localFrame⟩, r.user⟩

/-- Keep byte effects and normalized PSC state across both faults and successes. -/
def history : List (Nat × Bool) → Bytes → MSt → Bytes × MSt
  | [], m, s => (m,s)
  | (va,wr)::ops, m, s => history ops (translate m s va wr).2.2.2 (advance s va wr)

theorem Coupled.history_safe {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) (ops : List (Nat × Bool)) :
    Coupled b t (history ops m s).1 (history ops m s).2 := by
  induction ops generalizing m s with
  | nil => exact h
  | cons op _ ih => exact ih (h.next op.1 op.2)

theorem image_no_cross {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (ops : List (Nat × Bool)) {va p : Nat} {wr : Bool} (low : va < KBASE)
    (success : let z := history ops (segment b) (cold b t)
               (translate z.1 z.2 va wr).1 = some p) : ¬ privateByte (peer t) p := by
  have h := (coupled_cold cert t).history_safe ops
  exact no_cross h.model h.ready low (wr := wr) success

end FormLang.Architecture.BootByteWalk
