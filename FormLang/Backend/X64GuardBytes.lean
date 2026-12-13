import FormLang.Backend.X64GuardTrace
import FormLang.Backend.X64Enc

/-! Admission for a complete guarded CFG body. PCs are instruction indices;
only decoder reads at their certified byte offsets are covered. As in TsoCfg,
operand indices are already physical registers and addresses are direct cells.
No loader, instruction-cache coherence or unaligned access claim. -/
namespace FormLang.Backend.X64.TsoCfg.GuardTrace
open Sys.Tso Control.Fence

private instance (i : XInstr) : Decidable (XOk i) := by
  cases i <;> simp only [XOk] <;> infer_instance

/-- Reject the RET sentinel used for unsupported effects. Never silently
encode out-of-range registers by truncating their numbers. -/
def emit (p : List Control.Instr) : Option (List UInt8) := do
  let code := lower (place p)
  guard (code.all (fun i => decide (XOk i) && i != .ret))
  (encFrom code 0 code).toOption

def admit (p : List Control.Instr) (bytes : List UInt8) := decide (emit p = some bytes)

theorem decoded {p bytes} (ok : admit p bytes) :
    let code := lower (place p)
    bytes.length = bpos code code.length ∧ ∀ k (hk : k < code.length),
      code[k] ≠ .ret ∧
      dec ((bytes.map UInt8.toNat).drop (bpos code k)) =
        some (withRel (relAt code k code[k]) code[k],blen code[k]) ∧
      ∀ o, code[k] = .jz o ∨ code[k] = .jmp o →
        0 ≤ (k : Int) + o ∧ (k : Int) + o ≤ code.length ∧
        (bpos code (k+1) : Int) + relAt code k code[k] = bpos code ((k : Int)+o).toNat := by
  intro code
  have h := of_decide_eq_true ok
  unfold emit at h
  change (do guard (code.all (fun i => decide (XOk i) && i != .ret));
              (encFrom code 0 code).toOption) = some bytes at h
  simp [_root_.guard] at h
  split at h
  · rename_i fields
    cases eq : encFrom code 0 code with
    | error => simp [eq,Except.toOption] at h
    | ok bs =>
      simp [eq,Except.toOption] at h
      subst bs
      obtain ⟨len,atPC⟩ := encodeAll_dec eq (fun i hi => (fields i hi).1)
      exact ⟨len,fun k hk => ⟨(fields _ (List.getElem_mem hk)).2,(atPC k hk).1,
        fun _ edge => relAt_target edge (atPC k hk).2⟩⟩
  · cases h

private theorem image_at {a xs} (tr : Prefix.Trace Step a xs) {x} (seen : x ∈ xs) :
    x.cpus.map Cpu.image = a.cpus.map Cpu.image := by
  induction tr with
  | stop => cases List.mem_singleton.mp seen; rfl
  | next act _ ih =>
    rcases List.mem_cons.mp seen with rfl | seen
    · rfl
    obtain ⟨i,hi,u,n,localStep,rfl⟩ := act
    rw [ih seen]
    simp only [List.map_set,localStep.image]
    rw [← List.map_set,List.set_getElem_self]

/-- At every represented native load site, even after a back edge, the
actual bytes decode to this load and no local store is still pending. -/
theorem load_bytes_words {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : WordInv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length)
    {bytes} (ok : admit s.cpus[j].image bytes) {rd ra}
    (ld : fetch x.cpus[j] = some (.ld rd ra)) :
    let u := x.cpus[j]
    u.buf = [] ∧ dec ((bytes.map UInt8.toNat).drop (bpos u.image u.pc.toNat)) =
      some (.ld rd ra,blen (.ld rd ra)) := by
  refine ⟨load_drained_words tr inv empty seen (List.getElem_mem hx) ld,?_⟩
  have atPC := congrArg (fun codes => codes[j]?) (image_at tr seen)
  simp [compileMachine,compileCpu,transform,instrument,List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hs] at atPC
  unfold fetch fetchX at ld
  split at ld
  · obtain ⟨hk,eq⟩ := List.getElem?_eq_some_iff.mp ld
    have info := (decoded ok).2
    rw [← atPC] at info
    have got := (info _ hk).2.1
    rw [eq] at got
    exact got
  · contradiction

theorem load_bytes {s xs} (tr : Prefix.Trace Step (compileMachine (transform s)) xs)
    (inv : Control.Inv s) (empty : ∀ u ∈ s.cpus, u.buf = [])
    {x} (seen : x ∈ xs) (j : Nat) (hx : j < x.cpus.length) (hs : j < s.cpus.length)
    {bytes} (ok : admit s.cpus[j].image bytes) {rd ra}
    (ld : fetch x.cpus[j] = some (.ld rd ra)) :
    let u := x.cpus[j]
    u.buf = [] ∧ dec ((bytes.map UInt8.toNat).drop (bpos u.image u.pc.toNat)) =
      some (.ld rd ra,blen (.ld rd ra)) :=
  load_bytes_words tr (of_boolean inv) empty seen j hx hs ok ld

end FormLang.Backend.X64.TsoCfg.GuardTrace
