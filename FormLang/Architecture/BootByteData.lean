import FormLang.Architecture.BootByteWalk
import FormLang.Architecture.BootCacheData

/-! Sequential byte loads and stores under a fixed accepted tenant root.
The normalized projection supplies paging-structure cache metadata, never the
payload byte. Addresses are explicit and below KBASE for user isolation. -/
namespace FormLang.Architecture.BootByteWalk
open X86 Sys.KBootPages BootCacheLive BootCacheWalk BootCacheData

private theorem byte_eq {m n : Bytes} (a : Nat) : ∀ len i, i < len →
    readLE m a len = readLE n a len → m (a+i) = n (a+i) := by
  intro len
  induction len generalizing a with
  | zero => intro i hi; omega
  | succ len ih =>
    intro i hi eq
    rw [readLE, readLE] at eq
    have := (m a).toNat_lt
    have := (n a).toNat_lt
    cases i with
    | zero => apply UInt8.toNat_inj.mp; simp only [Nat.add_zero]; omega
    | succ i =>
      rw [show a+(i+1) = a+1+i by omega]
      exact ih _ i (by omega) (by omega)

/-- Even writes to A/D flags preserve every byte of either private frame. -/
theorem Coupled.translation_frame {m : Bytes} {s : MSt} {b : ByteArray} {t v : Tenant}
    (h : Coupled b t m s) (va : Nat) (wr : Bool) {q : Nat} (hq : privateByte v q) :
    (translate m s va wr).2.2.2 q = m q := by
  let f := q/4096
  let i := q%4096/8
  have hi : i < 512 := by unfold i; omega
  have pos : privateByte v (f*4096+i) := by
    unfold privateByte at *
    unfold f i
    omega
  have eq := xlate_private h.ready.live h.ready.psc va _ wr pos
  rw [(translate_agrees h.model h.ready.psc va wr).post f i hi,h.model f i hi] at eq
  have same := byte_eq _ 8 (q%8) (Nat.mod_lt _ (by decide)) eq
  rwa [show f*4096+8*i+q%8 = q by unfold f i; omega] at same

private theorem unaffected (m : Bytes) (p : Nat) (x : UInt8) (a k : Nat)
    (ne : p < a ∨ a+k ≤ p) :
    readLE (fun j => if j = p then x else m j) a k = readLE m a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [readLE,readLE,ih _ (by omega),ite_eq_right (show a ≠ p by omega)]

/-- Re-derive the table view from the post-store bytes rather than treating
normalized physical indices as byte addresses. -/
def project (s : MSt) (m : Bytes) : MSt := { s with mem := tableWordView (word m) }

private theorem reproject {s : MSt} {b : ByteArray} {t : Tenant}
    (r : Ready b t s) (out : Bytes) (n : Nat → Nat) (model : Models out n)
    (tbl : Tables b n) : Coupled b t out {s with mem := n} := by
  refine ⟨model, ⟨r.live.certified,tbl,r.live.activeRoot⟩, ?_,
    ⟨r.tlb.globals,r.tlb.localFrame⟩,r.user⟩
  exact pscSound_tables (r := {s with mem := n}) r.live r.psc tbl rfl rfl

def put (m : Bytes) (p : Nat) (x : UInt8) : Bytes := fun j => if j = p then x else m j

theorem Coupled.store {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) {p : Nat} (hp : privateByte t p) (x : UInt8) :
    let out := put m p x
    Coupled b t out (project s out) := by
  intro out
  have tables : Tables b (tableWordView (word out)) := by
    intro v l hl i hi
    rw [view out (Sys.KBootPages.root v+l) i hi]
    have ne : p < (Sys.KBootPages.root v+l)*4096+8*i ∨
        (Sys.KBootPages.root v+l)*4096+8*i+8 ≤ p := by
      cases t <;> cases v <;> simp [privateByte,Sys.KBootPages.root] at hp ⊢ <;> omega
    have eq : word out ((Sys.KBootPages.root v+l)*4096+8*i) =
        word m ((Sys.KBootPages.root v+l)*4096+8*i) := unaffected m p x _ 8 ne
    rw [eq, ← h.model (Sys.KBootPages.root v+l) i hi]
    exact h.ready.live.tables v l hl i hi
  unfold project
  exact reproject h.ready out (tableWordView (word out)) (view out) tables

/-- `none` reads one byte. A write returns the byte it stored. Either can fault.
The address type excludes the model's unrestricted direct map. -/
structure Request where
  va : Fin KBASE
  payload : Option UInt8

structure Response where
  value : Option UInt8
  bytes : Bytes
  state : MSt

def executeByte (op : Request) (m : Bytes) (s : MSt) : Response :=
  let a := op.va.val
  let r := translate m s a op.payload.isSome
  let u := advance s a op.payload.isSome
  match r.1, op.payload with
  | none, _ => ⟨none,r.2.2.2,u⟩
  | some p, none => ⟨some (r.2.2.2 p),r.2.2.2,u⟩
  | some p, some x =>
    let out := put r.2.2.2 p x
    ⟨some x,out,project u out⟩

theorem Coupled.execute {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) (op : Request) :
    let r := executeByte op m s
    Coupled b t r.bytes r.state ∧ ∀ q, privateByte (peer t) q → r.bytes q = m q := by
  rcases op with ⟨a,_ | x⟩
  · simp only [executeByte,Option.isSome_none]
    cases (translate m s a.val false).1 <;>
      exact ⟨h.next _ _,fun _ hq => h.translation_frame _ _ hq⟩
  · simp only [executeByte,Option.isSome_some]
    cases hit : (translate m s a.val true).1 with
    | none => exact ⟨h.next _ _,fun _ hq => h.translation_frame _ _ hq⟩
    | some p =>
      have own := write_private h.ready a.isLt
        ((translate_agrees h.model h.ready.psc a.val true).pa.symm.trans hit)
      refine ⟨(h.next a.val true).store own x,?_⟩
      intro q hq
      have ne : q ≠ p := fun eq => no_cross h.model h.ready a.isLt (wr := true) hit (eq ▸ hq)
      exact (ite_eq_right ne).trans (h.translation_frame a.val true hq)

def runBytes : List Request → Bytes → MSt → Bytes × MSt
  | [], m, s => (m,s)
  | op::ops, m, s =>
    let r := executeByte op m s
    runBytes ops r.bytes r.state

theorem Coupled.run {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) (ops : List Request) :
    let r := runBytes ops m s
    Coupled b t r.1 r.2 ∧ ∀ q, privateByte (peer t) q → r.1 q = m q := by
  induction ops generalizing m s with
  | nil => exact ⟨h,fun _ _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨next,frame⟩ := h.execute op
    obtain ⟨last,rest⟩ := ih next
    exact ⟨last,fun q hq => (rest q hq).trans (frame q hq)⟩

/-- Literal peer bytes including unaligned offsets are unchanged, not merely
unchanged modulo page-table hardware flags. The peer can be either job. -/
theorem image_peer {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (ops : List Request) (q : Nat) (other : privateByte (peer t) q) :
    (runBytes ops (segment b) (cold b t)).1 q = segment b q :=
  ((coupled_cold cert t).run ops).2 q other


/-- A supervisor-selected root is an explicit boundary operation. The model
uses the checked job CR3, not an arbitrary user-provided PCID/no-flush bit. -/
def selectRoot (b : ByteArray) (t : Tenant) (s : MSt) : MSt :=
  (step (.movCr3 4) {s with reg := upd s.reg 4 (jobCR3 b t)}).1

theorem Coupled.switch {m : Bytes} {s : MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t m s) (incoming : Tenant) :
    Coupled b incoming m (selectRoot b incoming s) := by
  let u := {s with reg := upd s.reg 4 (jobCR3 b incoming)}
  have r := h.ready
  have pre : Ready b t u :=
    ⟨⟨r.live.certified,r.live.tables,r.live.activeRoot⟩,fun va k p hk hit => r.psc va k p hk hit,
      ⟨r.tlb.globals,r.tlb.localFrame⟩,r.user⟩
  exact ⟨h.model,pre.switch 4 rfl⟩

/-- A scheduled slice retains the previous tenant's byte memory, including
all cache and table effects required for the next certified slice. -/
def slice (b : ByteArray) (incoming : Tenant) (ops : List Request) (z : Bytes × MSt) :=
  runBytes ops z.1 (selectRoot b incoming z.2)

theorem Coupled.slice_safe {z : Bytes × MSt} {b : ByteArray} {t : Tenant}
    (h : Coupled b t z.1 z.2) (incoming : Tenant) (ops : List Request) :
    let r := slice b incoming ops z
    Coupled b incoming r.1 r.2 ∧ ∀ q, privateByte (peer incoming) q → r.1 q = z.1 q :=
  (h.switch incoming).run ops

theorem scheduled {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (schedule : List (Tenant × List Request)) :
    let z := schedule.foldl (fun z op => slice b op.1 op.2 z) (segment b,cold b t)
    Coupled b (schedule.foldl (fun _ op => op.1) t) z.1 z.2 := by
  suffices general : ∀ (z : Bytes × MSt) (v : Tenant), Coupled b v z.1 z.2 →
      let last := schedule.foldl (fun s op => slice b op.1 op.2 s) z
      Coupled b (schedule.foldl (fun _ op => op.1) v) last.1 last.2 from
    general _ t (coupled_cold cert t)
  induction schedule with
  | nil => exact fun _ _ h => h
  | cons op rest ih =>
    intro z v h
    exact ih (slice b op.1 op.2 z) op.1 (h.slice_safe op.1 op.2).1

end FormLang.Architecture.BootByteWalk
