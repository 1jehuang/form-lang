import FormLang.Architecture.ServiceResidentPagesWalk
import FormLang.Architecture.ServicePilotLoadedRun
import FormLang.Architecture.ServicePilotFrameMachine
import FormLang.Architecture.ServicePilotDenied

/-! Use the existing ELF32 `PT_LOAD` interpreter, not the pilot artifact or
its fixed segment extents. Only the resident envelope and the two linked
job/table checks are needed. Initial RAM and non-memory state are arbitrary. -/
namespace FormLang.Architecture.ServiceResidentPages
open Sys.KBootPages BootByteWalk
open Backend.X64 (XSt)
open ServicePilotLoadedRun (Segment decode segments load installed loadedSt)
open ServicePilotDenied (TableByte walk_writes)

variable {b : ByteArray}

private theorem decodeLoad {i off pa filesz memsz flags : Nat}
    (h : segment b i off pa filesz memsz flags) :
    decode b 52 i = some ⟨off,pa,filesz,memsz⟩ := by
  simp only [segment,decide_eq_true_eq] at h
  obtain ⟨ty,src,_,dst,sz,mem,_⟩ := h
  change (if field b i 0 = 1 then
    some (⟨field b i 4, field b i 12, field b i 16, field b i 20⟩ : Segment) else none) = _
  rw [ite_eq_left ty,src,dst,sz,mem]

/-- All four loads are obtained by decoding the file itself. In particular
no later load can replace a single table, arena, or job record byte. -/
theorem decoded (h : check b) :
    segments b = [⟨0x1000,0x100000,field b 0 16,field b 0 16⟩,
      ⟨0x2000,0x101000,0x16000,field b 1 20⟩,
      ⟨0x18000,field b 2 12,field b 2 16,field b 2 16⟩,
      ⟨field b 3 4,0x200000,field b 3 16,field b 3 16⟩] ∧
    0x16000 ≤ field b 1 20 ∧ 0x101000 + field b 1 20 ≤ field b 2 12 ∧
    field b 2 12 + field b 2 16 ≤ 0x200000 := by
  have env := (checked h).1
  simp only [envelope, Bool.and_eq_true, decide_eq_true_eq] at env
  obtain ⟨⟨⟨⟨⟨header,boot⟩,data⟩,controller⟩,guest⟩,_,_,sep,limit,_⟩ := env
  obtain ⟨_,_,_,_,table,_,_,count,stack,_⟩ := header
  refine ⟨?_,?_,sep,limit⟩
  · have skip : decode b 52 4 = none := by
      change le b (52 + 32*4) 4 = 0x6474e551 at stack
      rw [decode,ite_eq_right (show le b (52 + 32*4) 4 ≠ 1 by rw [stack]; decide)]
    rw [segments,table,count,show List.range 5 = [0,1,2,3,4] by rfl]
    simp only [List.filterMap_cons, decodeLoad boot, decodeLoad data,
      decodeLoad controller, decodeLoad guest, skip, List.filterMap_nil]
  · simp only [segment,decide_eq_true_eq] at data
    obtain ⟨_,_,_,_,_,_,_,_,_,size,_⟩ := data
    exact size

theorem data_byte (h : check b) (ram : Bytes) (a : Nat) (lo : 0x101000 ≤ a)
    (hi : a < 0x117000) : load b ram a = b[0x2000 + (a - 0x101000)]?.getD 0 := by
  obtain ⟨layout,size,sep,_⟩ := decoded h
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]

theorem cold_word (h : check b) (ram : Bytes) (a : Nat) (lo : 0x101000 ≤ a)
    (hi : a + 8 ≤ 0x117000) : word (load b ram) a = BootCacheWalk.byteImageMem b a := by
  suffices ∀ n a, 0x101000 ≤ a → a+n ≤ 0x117000 →
      readLE (load b ram) a n = le b (0x2000 + (a - 0x101000)) n from this 8 a lo hi
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p hp bound
    rw [readLE,le,data_byte h ram _ hp (by omega),ih _ (by omega) (by omega),
      show 0x2000+(p+1-0x101000) = 0x2000+(p-0x101000)+1 by omega]

theorem realizes (h : check b) (ram : Bytes) : BootCacheWalk.ByteRealizes b (word (load b ram)) := by
  intro t l hl i hi
  rw [cold_word h]
  · exact BootCacheWalk.byteImageMem_realizes b t l hl i hi
  all_goals cases t <;> simp only [root] <;> omega

/-- Nonvacuous input to the live frame builder: this loader supplies both
sets of physical table words and the exact root word of A's linked job. -/
theorem source (h : check b) (x : XSt) (ram : Bytes) :
    ServicePilotFrameMachine.Source b (loadedSt b x ram) :=
  ⟨ServicePilotTableBridge.byteTables_of_realizes (realizes h ram),
    (cold_word h ram (BootPair.token false + 8) (by decide) (by decide)).trans
      (ServicePilotIretLink.record_root b)⟩

theorem loaded_job (h : check b) (x : XSt) (ram : Bytes) (t : Tenant) :
    template (fun d => (loadedSt b x ram).m.mem (job t + d)) t := by
  have eq (d : Nat) (hd : d+8 ≤ 0x4000) :
      (loadedSt b x ram).m.mem (job t + d) = jobWord b t d := by
    refine cold_word h ram _ ?_ ?_
    all_goals unfold job; cases t <;> simp only [root] <;> omega
  simp (disch := decide) only [template,eq]
  exact (checked h).2.2 t

theorem peer_word (h : check b) (x : XSt) (ram : Bytes) :
    (loadedSt b x ram).m.mem (BootPair.token false + 16) = BootPair.token true :=
  (loaded_job h x ram .a).2.2.1

variable {m : Bytes}

private theorem byteOfRead {m n : Bytes} {p a k : Nat} (lo : p ≤ a) (hi : a < p+k)
    (same : readLE m p k = readLE n p k) : m a = n a := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [readLE,readLE] at same
    have := (m p).toNat_lt
    have := (n p).toNat_lt
    by_cases e : a = p
    · subst a; apply UInt8.toNat_inj.mp; omega
    · exact ih (p := p+1) (by omega) (by omega) (by omega)

/-- The normalized write-frame theorem applies to the *aligned containing
word*. In particular an unaligned observation is framed byte for byte. -/
theorem Ready.keep (h : Ready b m) (t : Tenant) (v a : Nat) (off : ¬ TableByte t a) :
    (walk b m t v).2.2 a = m a := by
  let f := a/4096
  let i := a%4096/8
  have hi : i < 512 := by unfold i; omega
  have outside : ¬ TableByte t (f*4096 + i) := by
    unfold f i
    unfold TableByte at off ⊢
    omega
  have r := (walk_writes (pages h.image) t v 3 true true false _ (by decide) h.tables
    (f*4096+i)).resolve_right outside
  rw [show ServicePilotDenied.tbase t 3 = root t * 4096 from rfl] at r
  have post := (walk_corresponds v 3 (root t) true true false m _ (view m)).post f i hi
  have eq := post.symm.trans (r.trans (view m f i hi))
  rw [walk, cr3 h.image]
  exact byteOfRead (p := f*4096+8*i) (k := 8) (by unfold f i; omega) (by unfold f i; omega) eq

theorem Ready.frame (h : Ready b m) (ops : List (Tenant × Nat)) (a : Nat)
    (off : ∀ t, ¬ TableByte t a) : ops.foldl (advance b) m a = m a := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons,ih (h.after op)]
    exact h.keep op.1 op.2 a (off op.1)

/-- The supervisor can address the arena contiguously. Its user aliases
are split by the peer slot and guard: the second half is the stack. -/
def arenaVA (t : Tenant) (i : Nat) :=
  if i < 4096 then Page.va t .data + i else Page.va t .stack + (i - 4096)

private theorem arenaLeaf (h : Ready b m) (t : Tenant) (i : Nat) (hi : i < 8192) :
    ∃ L : X86.Leaf, (walk b m t (arenaVA t i)).1 = some L ∧ L.u ∧ L.w ∧ L.nx ∧
      L.frame + arenaVA t i % 4096 = arena t + i := by
  unfold arenaVA
  split
  · next low =>
    obtain ⟨w,pa⟩ := h.mapping t .data i low
    rw [w]
    exact ⟨Page.leaf t .data,rfl,rfl,rfl,rfl,pa⟩
  · next high =>
    obtain ⟨w,pa⟩ := h.mapping t .stack (i-4096) (by omega)
    rw [w]
    refine ⟨Page.leaf t .stack,rfl,rfl,rfl,rfl,pa.trans ?_⟩
    change arena t + 4096 + (i-4096) = _
    omega

/-- Two sequential walks, using the first walk's post-RAM for the second,
resolve to the very same backing byte. `s` may be either supervisor root. -/
theorem Ready.shared (h : Ready b m) (s t : Tenant) (i : Nat) (hi : i < 8192) :
    let pa := arena t + i
    let va := arenaVA t i
    let k := walk b m s pa
    let u := walk b k.2.2 t va
    ∃ K L : X86.Leaf, k.1 = some K ∧ K.u = false ∧ K.w ∧ K.frame + pa % 4096 = pa ∧
      u.1 = some L ∧ L.u ∧ L.w ∧ L.nx ∧ L.frame + va % 4096 = pa ∧
      k.2.2 pa = m pa ∧ u.2.2 pa = m pa := by
  dsimp only
  have low : arena t + i < 0x200000 := by unfold arena; cases t <;> simp only [root] <;> omega
  have off (q : Tenant) : ¬ TableByte q (arena t + i) := by
    unfold TableByte arena
    cases q <;> cases t <;> simp only [root] <;> omega
  have kh := h.kernel s _ (.inl low)
  have kept := h.keep s (arena t + i) _ (off s)
  have next := h.after (s,arena t + i)
  simp only [advance] at next
  have same := (next.keep t (arenaVA t i) _ (off t)).trans kept
  obtain ⟨L,hit,user,w,nx,addr⟩ := arenaLeaf next t i hi
  simp only [kh] at hit kept same ⊢
  exact ⟨_, L, rfl, rfl, rfl, Nat.div_add_mod' _ _, hit, user,w,nx,addr,kept,same⟩

/-- From the actual checked file over any prior physical RAM and after any
finite sequence of four-level walks (including faults and root changes). -/
theorem resident (h : check b) (ram : Bytes) (ops : List (Tenant × Nat)) :
    let bytes := ops.foldl (advance b) (load b ram)
    Ready b bytes ∧
    (∀ t v L (s : X86.MSt) k, s.cpl = 3 → s.nxe → (walk b bytes t v).1 = some L →
      permits s k L → Isolated t k (L.frame + v % 4096)) ∧
    ∀ t i, i < 8192 → bytes (arena t + i) = b[0x2000 + (arena t + i - 0x101000)]?.getD 0 := by
  have boot := ready h (realizes h ram)
  have result := boot.history ops
  refine ⟨result, result.confined, ?_⟩
  intro t i hi
  refine (boot.frame ops _ ?_).trans (data_byte h ram _ ?_ ?_)
  · intro q; unfold TableByte arena; cases t <;> cases q <;> simp only [root] <;> omega
  all_goals unfold arena; cases t <;> simp only [root] <;> omega

end FormLang.Architecture.ServiceResidentPages
