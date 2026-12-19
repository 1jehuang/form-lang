import FormLang.Backend.X64TsoCfgGpBytes

/-! Full-width data and publication for decoded GP traces. `byteView` observes
only aligned cells of the existing TSO memory. Bytes are not separately
scheduled. A flush is still one atomic FIFO-head publication. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.Fenced
open Isa Sys.Tso
open TsoRefine (File Queue)

/-- These are address facts, not assumptions about cache hits, mapping or
permissions. Even the last byte stays in the same 64-byte and 4 KiB blocks. -/
structure Span (p : Nat) : Prop where
  aligned : p % 8 = 0
  fits : p + 7 < W64
  line : (p + 7) / 64 = p / 64
  page : (p + 7) / 4096 = p / 4096

theorem span {p : Nat} (aligned : p % 8 = 0) (fits : p + 7 < W64) : Span p :=
  ⟨aligned,fits,by omega,by omega⟩

/-- Little-endian lanes of shared memory. Use the same `le` and `leN` as
the backend, not a native-endian cast of a host array. -/
def byteView (m : File) (p : Nat) : UInt8 :=
  (le (m (p - p%8)) 8)[p%8]'(by rw [le_len]; omega)

def loadWord (m : Nat → UInt8) (p : Nat) : Nat :=
  leN (((List.range 8).map fun i => m (p+i)).map UInt8.toNat)

def writeWord (m : Nat → UInt8) (p w : Nat) : Nat → UInt8 := fun q =>
  if h : p ≤ q ∧ q < p+8 then (le w 8)[q-p]'(by rw [le_len]; omega) else m q

theorem load_word {m : File} {p : Nat} (aligned : p % 8 = 0) (fits : m p < W64) :
    loadWord (byteView m) p = m p := by
  have lanes : (List.range 8).map (fun i => byteView m (p+i)) = le (m p) 8 := by
    apply List.ext_getElem
    · simp [le_len]
    · intro i hi _
      simp only [List.length_map,List.length_range] at hi
      simp only [List.getElem_map,List.getElem_range,byteView]
      simp [show (p+i)%8 = i by omega]
  rw [loadWord,lanes,leN_le]
  exact Nat.mod_eq_of_lt fits

/-- Extensional equality includes the frame property for every byte outside
the written word, not just other addresses named by the source program. -/
theorem write_word (m : File) {p : Nat} (w) (aligned : p % 8 = 0) :
    byteView (upd m p w) = writeWord (byteView m) p w := by
  funext q
  unfold byteView writeWord upd
  by_cases inside : p ≤ q ∧ q < p+8
  · simp [inside,show q%8 = q-p by omega,show q-(q-p) = p by omega]
  · simp [inside,show q - q%8 ≠ p by omega]

/-- Exact retirement, including both enabledness and the unique result. -/
theorem load_iff {bytes u m v a r n} (hit : read bytes u.pc = some (.ld r a,n)) :
    Issue bytes u m v ↔
      v = {u with pc := u.pc+n,regs := upd u.regs r (readB u.buf m (u.regs a) % W64)} := by
  constructor
  · intro act
    cases act with
    | data f run => rw [hit] at f; cases f; cases run; rfl
    | test f | branch f | jump f => rw [hit] at f; cases f
  · rintro rfl; exact .data hit .load

theorem store_iff {bytes u m v a r n} (hit : read bytes u.pc = some (.st a r,n)) :
    Issue bytes u m v ↔
      v = {u with pc := u.pc+n,buf := u.buf ++ [(u.regs a,u.regs r % W64)]} := by
  constructor
  · intro act
    cases act with
    | data f run => rw [hit] at f; cases f; cases run; rfl
    | test f | branch f | jump f => rw [hit] at f; cases f
  · rintro rfl; exact .data hit .store

/-- `P` can retain provenance for every queued word, even if the CPU has
since reused its address and data registers or passed the end of the body. -/
def CpuWords (P : Nat → Nat → Prop) (r : File) (b : Queue) : Prop :=
  (∀ i, r i < W64) ∧ ∀ p w, (p,w) ∈ b → Span p ∧ w < W64 ∧ P p w

def Cells (P : Nat → Nat → Prop) (x : ByteMachine) : Prop :=
  (∀ p, p%8 = 0 → x.mem p < W64) ∧ ∀ u ∈ x.cpus, CpuWords P u.regs u.buf

private theorem update {r : File} (h : ∀ i, r i < W64) (d w) : ∀ i, upd r d (w%W64) i < W64 := by
  intro i; unfold upd; split
  · exact Nat.mod_lt _ (by decide)
  · exact h i

private theorem data_words {P i r b m s q} (inv : CpuWords P r b)
    (store : ∀ a c, i = .st a c → Span (r a) ∧ P (r a) (r c))
    (act : TsoRefine.Retire ⟨[i],r,b⟩ m ⟨[],s,q⟩) : CpuWords P s q := by
  cases act with
  | store =>
    refine ⟨inv.1,fun p w hw => ?_⟩
    rcases List.mem_append.mp hw with h | last
    · exact inv.2 p w h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      rw [Nat.mod_eq_of_lt (inv.1 _)]
      exact ⟨(store _ _ rfl).1,inv.1 _,(store _ _ rfl).2⟩
  | fence => exact inv
  | _ => exact ⟨update inv.1 _ _,inv.2⟩

private theorem issue_words {P bytes u m v} (inv : CpuWords P u.regs u.buf)
    (store : ∀ a c n, read bytes u.pc = some (.st a c,n) → Span (u.regs a) ∧ P (u.regs a) (u.regs c))
    (act : Issue bytes u m v) : CpuWords P v.regs v.buf := by
  cases act with
  | data hit act => exact data_words inv (fun a c eq => store a c _ (by rw [← eq]; exact hit)) act
  | _ => exact inv

/-- Sufficient to check newly fetched stores. No closure premise on pending
queues, subsequent stores, foreign data or flushing times is required. -/
theorem Cells.step {P bytes x y} (inv : Cells P x)
    (store : ∀ i (hi : i < x.cpus.length) a c n, read (bytes i) x.cpus[i].pc = some (.st a c,n) →
      Span (x.cpus[i].regs a) ∧ P (x.cpus[i].regs a) (x.cpus[i].regs c))
    (act : ByteStep bytes x y) : Cells P y := by
  rcases act with ⟨i,hi,v,n,act,rfl⟩ | ⟨cpus,words⟩
  · have pre := inv.2 _ (List.getElem_mem hi)
    have post : (∀ p, p%8 = 0 → n p < W64) ∧ CpuWords P v.regs v.buf := by
      cases act with
      | issue act => exact ⟨inv.1,issue_words pre (store i hi) act⟩
      | flush head =>
        refine ⟨fun p hp => ?_,pre.1,fun p w h => pre.2 p w (by rw [head]; exact .tail _ h)⟩
        unfold upd; split
        · exact (pre.2 _ _ (by rw [head]; exact .head _)).2.1
        · exact inv.1 p hp
    refine ⟨post.1,fun u hu => ?_⟩
    rcases List.mem_or_eq_of_mem_set hu with old | rfl
    · exact inv.2 _ old
    · exact post.2
  · exact ⟨fun _ _ => words _,by rw [cpus]; exact inv.2⟩

/-- A local step is either a retirement leaving all shared memory unchanged,
or the publication of exactly the oldest queued word, with all eight lanes
and no other bytes changed by the write. -/
theorem Cells.local_effect {P x u v n bytes} (inv : Cells P x) (here : u ∈ x.cpus)
    (act : ByteLocal bytes u x.mem v n) :
    (Issue bytes u x.mem v ∧ n = x.mem) ∨
    ∃ p w b, u.buf = (p,w)::b ∧ v = {u with buf := b} ∧ Span p ∧ w < W64 ∧ P p w ∧
      n = upd x.mem p w ∧ byteView n = writeWord (byteView x.mem) p w ∧
      loadWord (byteView n) p = w := by
  cases act with
  | issue h => exact .inl ⟨h,rfl⟩
  | flush head =>
    obtain ⟨ok,small,src⟩ := (inv.2 _ here).2 _ _ (by rw [head]; exact .head _)
    refine .inr ⟨_,_,_,head,rfl,ok,small,src,rfl,write_word _ _ ok.aligned,?_⟩
    rw [load_word ok.aligned (by simpa [upd] using small)]; simp [upd]

end FormLang.Backend.X64.TsoCfg.Gp.Fenced
