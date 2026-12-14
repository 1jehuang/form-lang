import FormLang.X86

/-! # TLB entries kept by translations

A translation of `va` only touches TLB keys at `vpn va`, and a usable hit
leaves the TLB unchanged. So supervisor fills on other pages survive any
sequence of user loads and stores. `invlpg` and `movCr3` are separate. -/

namespace FormLang.Architecture.ServicePilotTlbKeep
open FormLang.X86

theorem xmiss_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    (xmiss s va wr).2.1 q v = s.tlb q v := by
  unfold xmiss
  generalize walkFrom s va = r
  rcases r with ⟨_ | L, n, m⟩
  · rfl
  · dsimp only
    split
    · simp [ne]
    · rfl

theorem xlate_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    (xlate s va wr).2.1 q v = s.tlb q v := by
  unfold xlate
  split
  · rfl
  · split
    · rfl
    · exact xmiss_other s va wr ne

/-- A usable hit never changes the TLB. -/
theorem xlate_hit (s : MSt) (va : Nat) (wr : Bool) (h : hitOk s va wr = true) :
    (xlate s va wr).2.1 = s.tlb := by
  unfold xlate
  by_cases k : KBASE ≤ va
  · simp [k]
  · simp [k, h]

theorem look_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    look (xlate s va wr).2.1 q v = look s.tlb q v := by
  simp only [look, xlate_other s va wr ne]


/-- Unprivileged data instructions. The model executes `invlpg`, `invpcid`,
`movCr3` and `wrmsr` at any CPL, so they are excluded here explicitly. -/
def Data : Insn → Prop
  | .mov _ _ | .add _ _ _ | .ld _ _ | .st _ _ => True
  | _ => False

theorem step_cr3 {i : Insn} (d : Data i) (s : MSt) : (step i s).1.cr3 = s.cr3 := by
  cases i <;> simp only [Data] at d <;> simp only [step]
  all_goals first | rfl | (split <;> rfl)

/-- Virtual address translated by a data step, if any. -/
def addr : Insn → MSt → Option Nat
  | .ld _ ra, s | .st ra _, s => some (s.reg ra)
  | _, _ => none

/-- A data step keeps the TLB entry at page `v` unless it accesses page `v`. -/
theorem step_keep {i : Insn} (d : Data i) (s : MSt) {q v : Nat}
    (ne : ∀ a, addr i s = some a → v ≠ vpn a) :
    (step i s).1.tlb q v = s.tlb q v := by
  cases i with
  | mov => rfl
  | add => rfl
  | ld rd ra =>
    have h := xlate_other s (s.reg ra) false (q := q) (ne _ rfl)
    simp only [step]
    revert h; generalize xlate s (s.reg ra) false = r; rcases r with ⟨_ | _, t, w, m⟩ <;> exact id
  | st ra rs =>
    have h := xlate_other s (s.reg ra) true (q := q) (ne _ rfl)
    simp only [step]
    revert h; generalize xlate s (s.reg ra) true = r; rcases r with ⟨_ | _, t, w, m⟩ <;> exact id
  | _ => exact absurd d id

/-- Run a list of instructions. -/
def run : List Insn → MSt → MSt
  | [], s => s
  | i :: is, s => run is (step i s).1

/-- Every TLB entry at page `v` survives a data-only run that never translates
an address on page `v`; CR3 (hence PCID) is unchanged. -/
theorem run_keep : ∀ (is : List Insn) (s : MSt) {v : Nat},
    (∀ i ∈ is, Data i) →
    (∀ k (h : k < is.length), ∀ a, addr is[k] (run (is.take k) s) = some a → v ≠ vpn a) →
    (∀ q, (run is s).tlb q v = s.tlb q v) ∧ (run is s).cr3 = s.cr3
  | [], _, _, _, _ => ⟨fun _ => rfl, rfl⟩
  | i :: is, s, v, d, ne => by
    have d0 : Data i := d i (List.mem_cons_self ..)
    have ih := run_keep is (step i s).1 (v := v) (fun j hj => d j (List.mem_cons_of_mem _ hj))
      (fun k hk a ha => ne (k+1) (by simp; omega) a (by simpa [run] using ha))
    refine ⟨fun q => (ih.1 q).trans (step_keep d0 s fun a ha => ne 0 (by simp) a (by simpa [run] using ha)),
      ih.2.trans (step_cr3 d0 s)⟩

instance : DecidablePred Data := fun i => by cases i <;> simp only [Data] <;> infer_instance

/-- CPL-3 execution as the hardware specifies it: a privileged instruction
(`movCr3`, `invlpg`, `invpcid`, `wrmsr`; `lfence` is excluded conservatively)
raises #GP and transfers to the supervisor before any effect, so the user run
stops there. Returns the state at the stop. -/
def urun : List Insn → MSt → MSt
  | [], s => s
  | i :: is, s => if Data i then urun is (step i s).1 else s

/-- Page `v` is never translated by the executed prefix of a user run. -/
def Avoids (v : Nat) : List Insn → MSt → Prop
  | [], _ => True
  | i :: is, s => Data i → (∀ a, addr i s = some a → v ≠ vpn a) ∧ Avoids v is (step i s).1

/-- Any user program, including privileged instructions, keeps TLB entries
on pages it never translates and leaves CR3 unchanged up to its #GP stop. -/
theorem urun_keep : ∀ (is : List Insn) (s : MSt) {v : Nat}, Avoids v is s →
    (∀ q, (urun is s).tlb q v = s.tlb q v) ∧ (urun is s).cr3 = s.cr3
  | [], _, _, _ => ⟨fun _ => rfl, rfl⟩
  | i :: is, s, v, h => by
    unfold urun
    by_cases d : Data i
    · simp only [d, ite_true]
      have ⟨ne, h'⟩ := h d
      have ih := urun_keep is (step i s).1 h'
      exact ⟨fun q => (ih.1 q).trans (step_keep d s ne), ih.2.trans (step_cr3 d s)⟩
    · rw [if_neg d]; exact ⟨fun _ => rfl, rfl⟩

/-- A CPL-3 access below `KBASE` to a page whose cached entry (if any) and walked
leaf (if any) both have U clear faults, whether it hits or misses. Supervisor
fills on that page therefore never authorize user access. NOTE: the model
translates `KBASE ≤ va` through the direct map at every CPL, so user code must
additionally be kept below `KBASE`; that is not a hardware property. -/
theorem user_sup_any (s : MSt) (va : Nat) (wr : Bool) (hk : va < KBASE) (hu : s.cpl = 3)
    (hc : ∀ f, look s.tlb (pcid s) (vpn va) = some f → uBit f = false)
    (hw : ∀ L c m, walkFrom s va = (some L, c, m) → L.u = false) :
    (xlate s va wr).1 = none := by
  unfold xlate
  simp only [Nat.not_le.mpr hk, if_false]
  split
  · rename_i ho
    unfold hitOk at ho
    revert ho hc
    cases h : look s.tlb (pcid s) (vpn va) with
    | none => simp
    | some f => intro hc _; simp [allowed, hc f rfl, hu]
  · unfold xmiss
    revert hw
    rcases walkFrom s va with ⟨_ | L, c, m⟩
    · simp
    · intro hw; simp [allowed, hw L c m rfl, hu]

end FormLang.Architecture.ServicePilotTlbKeep
