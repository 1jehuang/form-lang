import FormLang.Stage2.ProofVectorLive

/-!
# Physical byte provenance in the live mixed machine

These are statements about normal retirements under `ProofVectorLiveMachine`'s
coherent, non-interfering RAM and fixed translation regime. The four active
lanes are translated independently. No hardware ordering of their accesses,
fault delivery or partial effects of faulting stores are specified here.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativeBootstrap NativePhysical NativeTrapRun
open Simd (Word Reg Lane Vec)
open Simd.VectorPatch (Env Op)
open Boot (Input Start)

variable {file : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {e : Env}
  {i j n q va pa b : Nat} {c u : CPU} {op : Op} {w : Word}

/-- Physical footprint of the mapped data words supplied by the caller.
This predicate does not inspect the current contents of RAM. -/
def BackedByte (d : Input) (q : Nat) : Prop :=
  ∃ a b, Simd.Ram a ∧ d.backed a = true ∧ b < 8 ∧ q = wordPA a + b

/-- The virtual address and the value come from the pre-instruction CPU.
For a unit store, retain the particular active source lane. -/
inductive StoreSource (c : CPU) : Op → Nat → Word → Prop where
  | sd (r a : Nat) : StoreSource c (.rv (.sd r a)) (c.rd a).toNat (c.rd r)
  | lane (v : Reg) (a : Nat) (l : Lane) : StoreSource c (.unit64 true v a)
      ((c.rd a).toNat + 8*l.val) (c.lanes v l)

/-- A store targets a byte even when the byte already has the written value. -/
def WritesByte (d : Input) (t : NativeBootStub.State) (c : CPU) (op : Op) (q : Nat) : Prop :=
  ∃ va pa w b, StoreSource c op va w ∧ Access d t c.ram va pa ∧ b < 8 ∧ q = pa + b

private theorem outside {p : Nat} (miss : ∀ b < 8, q ≠ p + b) : q < p ∨ p+8 ≤ q := by
  by_cases lo : q < p
  · exact .inl lo
  exact .inr (Nat.le_of_not_gt fun hi => miss (q-p) (by omega) (by omega))

/-- Non-stores and all bytes missed by a retired store are a physical frame,
without restricting queries to observable RAM or even mapped addresses. -/
theorem Exec.byte_frame (step : Exec d t e op i c j u) (miss : ¬ WritesByte d t c op q) :
    u.ram q = c.ram q := by
  unfold Exec at step
  split at step
  · obtain ⟨_,_,_,rfl⟩ := step
    rfl
  · obtain ⟨_,p,acc,rfl⟩ := step
    apply store_frame
    exact outside fun b hb eq => miss ⟨_,p,_,b,.sd _ _,acc,hb,eq⟩
  · rename_i st v a
    obtain ⟨_,_,_,p,lanes,rfl⟩ := step
    cases st
    · rfl
    · have skip (l : Lane) : q < p l ∨ p l + 8 ≤ q :=
        outside fun b hb eq => miss ⟨_,_,_,b,.lane v a l,lanes l,hb,eq⟩
      change write4 c.ram p (c.lanes v) q = c.ram q
      simp only [write4,store_frame (skip 3),store_frame (skip 2),store_frame (skip 1),
        store_frame (skip 0)]
  · obtain ⟨_,_,rfl⟩ := step
    rfl

private theorem store_digit (m : Bytes) (p v : Nat) (hb : b < 8) :
    store m p v (p+b) = digit v b := by
  rw [store,ite_eq_left (by omega),Nat.add_sub_cancel_left]

private theorem write4_digit {m : Bytes} {p : Lane → Nat} {base : Nat}
    (start : Start file d t) (image : Resident file m)
    (lanes : ∀ l : Lane, Access d t m (base + 8*l.val) (p l)) (v : Vec)
    (k : Lane) (hb : b < 8) :
    write4 m p v (p k + b) = digit (v k).toNat b := by
  have skip (l : Lane) (ne : k ≠ l) (s : Bytes) :
      store s (p l) (v l).toNat (p k + b) = s (p k + b) := by
    apply store_frame
    exact outside fun _ hy eq => ne (unit_byte_injective start image lanes hb hy eq).1
  have which : ∀ k : Lane, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  simp only [write4]
  rcases which k with rfl | rfl | rfl | rfl
  · rw [skip 3 (by decide),skip 2 (by decide),skip 1 (by decide),store_digit _ _ _ hb]
  · rw [skip 3 (by decide),skip 2 (by decide),store_digit _ _ _ hb]
  · rw [skip 3 (by decide),store_digit _ _ _ hb]
  · exact store_digit _ _ _ hb

/-- Re-establish an access from the resident tables in another RAM, rather
than assuming the result of the earlier walk is still valid. -/
theorem Access.retain {m m' : Bytes} (acc : Access d t m va pa) (start : Start file d t)
    (image : Resident file m) (later : Resident file m') : Access d t m' va pa :=
  (access_iff start later).mpr ((access_iff start image).mp acc)

/-- All eight bytes, including unchanged ones, are the source digits. Each
byte walks to its physical location both before and after the instruction. -/
theorem Exec.store_bytes (step : Exec d t e op i c j u) (start : Start file d t)
    (image : Resident file c.ram) (src : StoreSource c op va w) :
    ∃ pa, Access d t c.ram va pa ∧ ∀ b < 8,
      u.ram (pa+b) = digit w.toNat b ∧
      NativeLive.walk (t.csr CSR_SATP) c.ram (va+b) = some (pa+b) ∧
      NativeLive.walk (t.csr CSR_SATP) u.ram (va+b) = some (pa+b) := by
  have later := (step.project start image).2
  have written : ∃ pa, Access d t c.ram va pa ∧
      ∀ b < 8, u.ram (pa+b) = digit w.toNat b := by
    cases src with
    | sd r a =>
      obtain ⟨_,p,acc,rfl⟩ := step
      exact ⟨p,acc,fun _ hb => store_digit _ _ _ hb⟩
    | lane v a l =>
      obtain ⟨_,_,_,p,lanes,rfl⟩ := step
      exact ⟨p l,lanes l,fun _ hb => write4_digit start image lanes (c.lanes v) l hb⟩
  obtain ⟨p,acc,eq⟩ := written
  exact ⟨p,acc,fun b hb => ⟨eq b hb,acc.bytes start image b hb,
    (acc.retain start image later).bytes start later b hb⟩⟩

/-- No fetched instruction at a retirement count strictly below `n` from
this state targets `q`. In particular, a pending store at `n` does not count. -/
def Unwritten (d : Input) (t : NativeBootStub.State) (e : Env)
    (i : Nat) (c : CPU) (n q : Nat) : Prop :=
  ∀ {m k s op}, m < n → Run d t e i c k s m → fetch t s.ram k = some op →
    ¬ WritesByte d t s op q

private theorem Unwritten.step (no : Unwritten d t e j u n q)
    (word : fetch t c.ram i = some op) (step : Exec d t e op i c j u)
    (miss : ¬ WritesByte d t c op q) : Unwritten d t e i c (n+1) q := by
  intro m k s op' lt run hit
  cases run with
  | refl =>
    cases Option.some.inj (word.symm.trans hit)
    exact miss
  | step first exec tail =>
    cases Option.some.inj (word.symm.trans first)
    obtain ⟨rfl,rfl⟩ := step.unique exec
    exact no (Nat.lt_of_succ_lt_succ lt) tail hit

/-- An actual retirement with exact prefix and suffix lengths. The suffix
has no later store to the byte, not merely the same final byte value. -/
structure LastStore (d : Input) (t : NativeBootStub.State) (e : Env)
    (i : Nat) (c : CPU) (j : Nat) (u : CPU) (n q : Nat) where
  before : Nat
  pc : Nat
  state : CPU
  op : Op
  next : Nat
  result : CPU
  after : Nat
  va : Nat
  pa : Nat
  value : Word
  offset : Nat
  count : before + 1 + after = n
  earlier : Run d t e i c pc state before
  fetched : fetch t state.ram pc = some op
  exec : Exec d t e op pc state next result
  source : StoreSource state op va value
  access : Access d t state.ram va pa
  bound : offset < 8
  address : q = pa + offset
  later : Run d t e next result j u after
  unwritten : Unwritten d t e next result after q

theorem LastStore.writes (last : LastStore d t e i c j u n q) :
    WritesByte d t last.state last.op q :=
  ⟨_,_,_,_,last.source,last.access,last.bound,last.address⟩

/-- Inspect the suffix first. Even a store which leaves the queried byte
unchanged supersedes any earlier writer to that byte. -/
theorem Run.last_store (run : Run d t e i c j u n) (q : Nat) :
    (Unwritten d t e i c n q ∧ u.ram q = c.ram q) ∨
      Nonempty (LastStore d t e i c j u n q) := by
  induction run with
  | refl => exact .inl ⟨by intro _ _ _ _ lt; exact (Nat.not_lt_zero _ lt).elim,rfl⟩
  | @step i c op j u k s n word step tail ih =>
    rcases ih with ⟨no,eq⟩ | ⟨⟨last⟩⟩
    · by_cases hit : WritesByte d t c op q
      · obtain ⟨va,pa,w,b,src,acc,hb,addr⟩ := hit
        exact .inr ⟨{
          before := 0, pc := i, state := c, op := op, next := j, result := u, after := n
          va := va, pa := pa, value := w, offset := b, count := by omega
          earlier := .refl, fetched := word, exec := step, source := src, access := acc
          bound := hb, address := addr, later := tail, unwritten := no }⟩
      · exact .inl ⟨no.step word step hit,eq.trans (step.byte_frame hit)⟩
    · exact .inr ⟨{ last with
        before := last.before + 1
        count := by have := last.count; omega
        earlier := .step word step last.earlier }⟩

/-- Every subprefix of a write-free segment keeps the initial byte. -/
theorem Unwritten.frame {m : Nat} (no : Unwritten d t e i c n q) (len : m ≤ n)
    (run : Run d t e i c j u m) : u.ram q = c.ram q := by
  rcases run.last_store q with ⟨_,eq⟩ | ⟨⟨last⟩⟩
  · exact eq
  have lt : last.before < n := by have := last.count; omega
  exact (no lt last.earlier last.fetched last.writes).elim

theorem LastStore.same (last : LastStore d t e i c j u n q) : u.ram q = last.result.ram q :=
  Unwritten.frame last.unwritten (Nat.le_refl _) last.later

/-- The physical footprint is exactly the union of the eight-byte spans
accessible through the current resident tables, with a walk for each byte. -/
theorem backed_byte_iff_walk {m : Bytes} (start : Start file d t) (image : Resident file m) :
    BackedByte d q ↔ ∃ va pa b, Access d t m va pa ∧ b < 8 ∧ q = pa + b ∧
      NativeLive.walk (t.csr CSR_SATP) m (va+b) = some q := by
  constructor
  · rintro ⟨a,b,ram,bk,hb,rfl⟩
    have acc : Access d t m (GP_VA + 8*a) (wordPA a) :=
      (access_iff start image).mpr ⟨a,ram,bk,rfl,rfl⟩
    exact ⟨_,_,b,acc,hb,rfl,acc.bytes start image b hb⟩
  · rintro ⟨va,pa,b,acc,hb,rfl,_⟩
    obtain ⟨a,ram,bk,_,rfl⟩ := (access_iff start image).mp acc
    exact ⟨a,b,ram,bk,hb,rfl⟩

theorem WritesByte.backed (hit : WritesByte d t c op q) (start : Start file d t)
    (image : Resident file c.ram) : BackedByte d q := by
  obtain ⟨_,_,_,b,_,acc,hb,rfl⟩ := hit
  exact (backed_byte_iff_walk start image).mpr ⟨_,_,_,acc,hb,rfl,acc.bytes start image b hb⟩

/-- No normal retirement can even target a physical byte outside the
footprint. This covers unmapped bytes and holes in the backing map. -/
theorem Unwritten.of_outside (start : Start file d t) (image : Resident file c.ram)
    (miss : ¬ BackedByte d q) : Unwritten d t e i c n q := by
  intro _ _ _ _ _ earlier _ hit
  exact miss (hit.backed start (earlier.resident start image))

/-- At every reached count, every other physical byte retains its exact
post-boot value. No address-range or observability premise is needed. -/
theorem byte_frame (start : Start file d t) (run : Prefix d t e i c n)
    (miss : ¬ BackedByte d q) : c.ram q = Boot.bytes t q :=
  Unwritten.frame (Unwritten.of_outside start start.resident miss) (Nat.le_refl n) run

/-- In particular a mapped but unavailable word still contains the caller's
original bytes, even though it has no value in the mixed word projection. -/
theorem unbacked_byte_frame {a : Nat} (start : Start file d t) (run : Prefix d t e i c n)
    (ram : Simd.Ram a) (missing : d.backed a = false) (hb : b < 8) :
    c.ram (wordPA a + b) = d.ram (wordPA a + b) := by
  have miss : ¬ BackedByte d (wordPA a + b) := by
    rintro ⟨_,_,_,bk,hx,eq⟩
    obtain ⟨rfl,_⟩ := NativeMapping.wordPA_byte_injective hb hx eq
    exact Bool.false_ne_true (missing.symm.trans bk)
  have lo := (NativeMapping.wordPA_bounds ram).1
  have : DIGITS ≤ DATA_PA := by decide
  rw [byte_frame start run miss,start.memory,place_outside start.fits (.inr (by omega))]

/-- A successful word access retains all eight translations through any
number of further retirements, including stores to the same word. -/
theorem Access.run_bytes (acc : Access d t c.ram va pa) (start : Start file d t)
    (image : Resident file c.ram) (run : Run d t e i c j u n) :
    ∀ b < 8, NativeLive.walk (t.csr CSR_SATP) u.ram (va+b) = some (pa+b) := by
  have later := run.resident start image
  exact (acc.retain start image later).bytes start later

/-- The actual writer's address, source byte and translations, including
the walk in the final RAM rather than just the RAM at instruction issue. -/
structure LastStore.Translated (last : LastStore d t e i c j u n q) : Prop where
  mapped : ∃ a, Simd.Ram a ∧ d.backed a = true ∧ last.va = GP_VA + 8*a ∧ last.pa = wordPA a
  byte : u.ram q = digit last.value.toNat last.offset
  atIssue : NativeLive.walk (t.csr CSR_SATP) last.state.ram (last.va + last.offset) = some q
  atRetire : NativeLive.walk (t.csr CSR_SATP) last.result.ram (last.va + last.offset) = some q
  current : NativeLive.walk (t.csr CSR_SATP) u.ram (last.va + last.offset) = some q

theorem LastStore.translated (last : LastStore d t e i c j u n q) (start : Start file d t)
    (image : Resident file c.ram) : last.Translated := by
  have now := last.earlier.resident start image
  obtain ⟨p,acc,bytes⟩ := last.exec.store_bytes start now last.source
  have eq : p = last.pa := Option.some.inj (acc.1.2.2.symm.trans last.access.1.2.2)
  subst p
  obtain ⟨value,issue,retire⟩ := bytes last.offset last.bound
  have current := last.access.run_bytes start now (.step last.fetched last.exec last.later)
    last.offset last.bound
  rw [← last.address] at value issue retire current
  exact ⟨(access_iff start now).mp last.access,last.same.trans value,issue,retire,current⟩

/-- Any changed physical byte was supplied by an actual reached SD or active
unit-store lane. The suffix excludes even a second write of the same digit. -/
theorem changed_byte (start : Start file d t) (run : Prefix d t e i c n)
    (changed : c.ram q ≠ Boot.bytes t q) :
    ∃ last : LastStore d t e 0 (CPU.initial d t) i c n q, last.Translated := by
  rcases run.last_store q with ⟨_,eq⟩ | ⟨⟨last⟩⟩
  · exact (changed eq).elim
  exact ⟨last,last.translated start start.resident⟩

open Simd.VectorMixed (Path ScalarRAM native unpack)
open Boot (Launch code bytes)

/-- The existing mixed path and reachable instruction are unchanged. For
each changed byte, the writer itself is also a fetch from the installed
code, with all four instruction translations in its then-current RAM.
As in `project` and `next`, this reverse simulation requires `ScalarRAM`. -/
theorem prefix_frame {p : NamedVector.Program} {isa : Artifact.Bytes}
    (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (run : Prefix d t e i c n) :
    Path (native e (code file (bytes t))) 0 (d.project t) i (c.project d) n ∧
    Resident file c.ram ∧
    (∃ w op, Fetched t c.ram i w op ∧ Simd.VectorMixed.fetch (code file (bytes t)) i = some op) ∧
    (∀ q, ¬ BackedByte d q → c.ram q = bytes t q) ∧
    ∀ q, c.ram q ≠ bytes t q → ∃ last : LastStore d t e 0 (CPU.initial d t) i c n q,
      last.Translated ∧ ∃ w, Fetched t last.state.ram last.pc w last.op ∧
        Simd.VectorMixed.fetch (code file (bytes t)) last.pc = some last.op := by
  obtain ⟨image,pc⟩ := next launch safe run
  refine ⟨project launch safe run,image,pc,fun _ => byte_frame launch.toStart run,?_⟩
  intro q changed
  obtain ⟨last,ok⟩ := changed_byte launch.toStart run changed
  obtain ⟨_,word,op,hit,dec⟩ := next launch safe last.earlier
  have eq : op = last.op := Option.some.inj (hit.decoded.symm.trans last.fetched)
  subst op
  exact ⟨last,ok,word,hit,dec⟩

end FormLang.Stage2.ProofVector.Live
