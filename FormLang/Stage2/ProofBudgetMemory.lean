import FormLang.Stage2.ProofPortRun

/-!
# A canonical fresh guest call with sparse byte memory

A proof service need not receive a proposed initial state, reply or
register file. Map the actual argument into the concrete scattered
window. Reading a byte computes one argument index, not a materialized
128 MiB list. Oversized words are truncated; the caller proof establishes
that truncation is invisible at every reached call.
-/
namespace FormLang.Stage2.ProofDriver.Budget
open Artifact (Bytes)
open LinuxSeed (guestWords guestBase address imageBase)
open LinuxExec (State Entry Steps view returnIP arena bank)
open LinuxExec.Staging (window initial stack phys ps)

open Hardware.MemoryAccess (Ram encode)

def memory (m : RAM) : Ram := fun p =>
  let off := p/2 - guestBase
  if off/8 < guestWords then UInt8.ofNat (m (off/8) / 256^(off%8)) else 0

def start (m : RAM) := initial (memory m)

theorem entry (m : RAM) : Entry window (start m) := LinuxExec.Staging.entry _

private theorem ext_word {u v : Ram} {a : Nat}
    (same : ∀ p ∈ ps a, u p = v p) : window.word u a = window.word v a := by
  change Hardware.MemoryAccess.decode u (ps a) = Hardware.MemoryAccess.decode v (ps a)
  generalize ps a = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    rw [Hardware.MemoryAccess.decode,Hardware.MemoryAccess.decode,head,ih tail]

private theorem raw (m : RAM) {a p : Nat} (free : a+8 ≤ stack ∨ stack+8 ≤ a)
    (hit : p ∈ ps a) : (start m).mem p = memory m p := by
  apply Hardware.MemoryAccess.encode_frame (ps stack)
  intro overlap
  obtain ⟨_,_,e⟩ := List.mem_range'.mp hit
  obtain ⟨_,_,f⟩ := List.mem_range'.mp overlap
  unfold phys at e f
  omega

theorem fresh (m : RAM) (i : Nat) (hi : i ≤ 26) : (view window (start m)).regs i = 0 := by
  let a := bank stack i
  have eq : window.word (start m).mem a = window.word (fun _ => 0) a := by
    apply ext_word
    intro p hit
    rw [raw m (.inr (by unfold a bank; omega)) hit]
    obtain ⟨_,_,e⟩ := List.mem_range'.mp hit
    unfold a bank phys stack at e
    unfold memory
    dsimp only
    exact ite_eq_right (by unfold guestBase guestWords; omega)
  change window.word (start m).mem a = 0
  rw [eq]
  change Hardware.MemoryAccess.decode (fun _ => 0) (ps a) = 0
  generalize ps a = xs
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [Hardware.MemoryAccess.decode,ih]; rfl

theorem word (m : RAM) {i : Nat} (hi : i < guestWords) :
    (view window (start m)).mem i = m i % 2^64 := by
  have small : arena i + 8 ≤ stack := by unfold guestWords at hi; unfold arena guestBase stack; omega
  have nd : (ps (arena i)).Nodup := window.distinct _ (.ram hi)
  change window.word (start m).mem (arena i) = _
  refine Eq.trans (ext_word (v := encode (memory m) (m i) (ps (arena i))) ?_) ?_
  · intro p hit
    rw [raw m (.inl small) hit]
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hit
    rw [Hardware.MemoryAccess.encode_byte _ nd _ _ _ hj]
    unfold ps at hj ⊢
    rw [List.getElem_range']
    rw [List.length_range'] at hj
    have ix : (phys (arena i) + 2*j)/2 - guestBase = 8*i+j := by unfold phys arena; omega
    simp only [memory,ix,show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega,hi,↓reduceIte]
  · change Hardware.MemoryAccess.decode _ (ps (arena i)) = _
    rw [Hardware.YmmMemory.decode_encode _ _ _ nd,ps,List.length_range']

end FormLang.Stage2.ProofDriver.Budget
