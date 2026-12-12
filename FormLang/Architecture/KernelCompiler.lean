import FormLang.Sys.KImage

/-! End-to-end, source-to-image isolation for the translating Form handler.
The compiler fetches from a supplied image. The resulting handler fetches from
that compiler's output. No trusted reassembly is inserted between the runs.
The machine is Form's immutable word-code model, not the paired x86 ELF. -/
namespace FormLang.Architecture.KernelCompiler
open Isa Sys Syscall KCapstone KCapstone2 KImage SelfHost Front Stage2
open FormLang.Tenancy.Spec (Op purge)

/-- The bytes of a particular handler, not a certificate for another program. -/
structure Handler (KF PO VS : Nat) where
  image : Memory
  checked : Valid image (kcall2 KF PO VS)

/-- Acceptance is independent of how the image was generated. -/
def accept (KF PO VS : Nat) (words : List Nat) : Bool :=
  words == assemble (compile (kcall2 KF PO VS))

theorem accept_iff (KF PO VS : Nat) (words : List Nat) :
    accept KF PO VS words = true ↔ words = assemble (compile (kcall2 KF PO VS)) := by
  simp [accept]

/-- An untrusted producer can submit word images for exact checking. -/
def ofWords (KF PO VS : Nat) (words : List Nat) (ok : accept KF PO VS words = true) : Handler KF PO VS where
  image := loadImg (fun _ => 0) OUT words
  checked := by
    rw [(accept_iff ..).mp ok]
    intro i hi
    simp [loadImg, hi, getElem!_pos]

/-- Little-endian image words. Trailing bytes are rejected by `acceptBytes`. -/
def little (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (b[off]?.getD 0).toNat + 256 * little b (off+1) n

def decoded (b : ByteArray) : List Nat :=
  (List.range (b.size / 8)).map fun i => little b (8*i) 8

def acceptBytes (KF PO VS : Nat) (b : ByteArray) : Bool :=
  decide (b.size % 8 = 0) && accept KF PO VS (decoded b)

def ofBytes (KF PO VS : Nat) (b : ByteArray) (ok : acceptBytes KF PO VS b = true) : Handler KF PO VS :=
  ofWords KF PO VS (decoded b) (Bool.and_eq_true_iff.mp ok).2

theorem sameBytes {KF PO VS : Nat} {b : ByteArray} (ok : acceptBytes KF PO VS b = true) :
    b.size % 8 = 0 ∧ decoded b = assemble (compile (kcall2 KF PO VS)) := by
  obtain ⟨aligned, image⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true aligned, (accept_iff ..).mp image⟩

/-- The complete source compiler must execute, not just parse, to produce a
handler certificate. Both its actual output length and image are retained. -/
theorem build {KF PO VS : Nat} (compiler : Memory) (valid : Valid compiler pipeline)
    (source : List Nat) (parsed : parse source = some (kcall2 KF PO VS))
    (nz : ∀ c ∈ source, c ≠ 0) (s : MSt) (input : At s.mem TXT (source ++ [0]))
    (size : TXT + source.length < IN) :
    ∃ t cost, Execute compiler pipeline s t cost ∧
      Valid t.mem (kcall2 KF PO VS) ∧
      t.mem LENW = OUT + (assemble (compile (kcall2 KF PO VS))).length :=
  compile_handler compiler valid source parsed nz s input size

variable {N KF PO VS : Nat} (artifact : Handler KF PO VS)

/-- Every history uses the supplied artifact for each translated syscall.
Layout, ownership and permitted kernel interference remain explicit. -/
theorem isolation (layout : Layout2 N KF PO VS pt own) (P : Nat) (u : Nat)
    {events s L R} (users : Users N events) (inv : Inv2 N PO VS pt own s.mem s)
    (full : History artifact.image N KF PO VS pt own u events s L)
    (solo : History artifact.image N KF PO VS pt own u (purge u events) s R) :
    L = R ∧ L.map Prod.snd = (purge u (xlate s.mem pt VS events)).map
      (fun p => kcost2 p.2 (decide (own (opAddr p.2) = u))) :=
  capstone artifact.checked layout P users inv full solo

/-- One statement binds source compilation, actual output fetch, noninterference
and exact observations. It does not assume any output-is-correct premise. -/
theorem source_to_isolation {KF PO VS : Nat} (compiler : Memory) (valid : Valid compiler pipeline)
    (source : List Nat) (parsed : parse source = some (kcall2 KF PO VS))
    (nz : ∀ c ∈ source, c ≠ 0) (s : MSt) (input : At s.mem TXT (source ++ [0]))
    (size : TXT + source.length < IN) :
    ∃ t cost, Execute compiler pipeline s t cost ∧
      ∃ artifact : Handler KF PO VS, artifact.image = t.mem ∧
      t.mem LENW = OUT + (assemble (compile (kcall2 KF PO VS))).length ∧
      ∀ (N : Nat) (pt own : Memory), Layout2 N KF PO VS pt own →
      ∀ (_P u : Nat) events state L R, Users N events → Inv2 N PO VS pt own state.mem state →
      History artifact.image N KF PO VS pt own u events state L →
      History artifact.image N KF PO VS pt own u (purge u events) state R →
      L = R ∧ L.map Prod.snd = (purge u (xlate state.mem pt VS events)).map
        (fun p => kcost2 p.2 (decide (own (opAddr p.2) = u))) := by
  obtain ⟨t, c, run, image, len⟩ := build compiler valid source parsed nz s input size
  refine ⟨t, c, run, ⟨t.mem, image⟩, rfl, len, ?_⟩
  intro N pt own layout P u events state L R users inv full solo
  exact capstone image layout P users inv full solo
end FormLang.Architecture.KernelCompiler
