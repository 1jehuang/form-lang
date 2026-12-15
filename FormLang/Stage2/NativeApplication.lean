import FormLang.Stage2.NativeApplicationBoot
import FormLang.Stage2.NativeBackward
import FormLang.Stage2.NativeMappedLowering
import FormLang.Stage2.NativeInputHandoff

/-! Observable semantics of scalar application files. RAM execution uses
actual bytes for every data access. The executable image is immutable and
fetch uses the decoded segment. RAM permissions, the static data translation
and the trap/monitor assumptions are those of NativePhysical and ApplicationBoot.
The application input is independent of the compiler's source and work RAM. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativePhysical

def AvoidsUART (C : List Instr) (s : MSt) : Prop :=
  ∀ {pc v k i}, Steps C 0 s pc v k → fetch C pc = some i → ramGuard i v = true

/-- A consumer observation contains neither source semantics nor an assumed
word-memory postcondition. Even the stopping PC and count can be arbitrary. -/
def RamHalt (file : Artifact.Bytes) (t : RSt) (m : NativePhysical.Bytes)
    (pc : Int) (v : RSt) (b : NativePhysical.Bytes) (n : Nat) : Prop :=
  ∃ P, decodePayload file = some P ∧ RamRun P 0 t m pc v b n ∧ fetchR P pc = some .ecall

/-- Compare the physical bytes, not just the unused word-memory shadow. -/
def Observes (u : MSt) (v : RSt) (b : NativePhysical.Bytes) : Prop :=
  (∀ i ≤ 26, v.rd (5+i) = u.regs i) ∧
  ∀ a, NativeMapping.Mapped a → readLE b (wordPA a) 8 = u.mem a

theorem observes {u v b} (rel : Rel GP_VA Resource.memoryEnd u v) (mem : Corresponds b v) :
    Observes u v b := by
  refine ⟨fun _ hi => rel.rd hi, fun a ha => ?_⟩
  exact (mem a ha).trans (rel.mem a ha.1)

/-- An evaluation reaches ECALL at the relocated end, with its full state
and dynamic instruction count. The terminal instruction is not retired. -/
theorem physical_sound {p xs s t m u c} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (safe : ReachableSafe (compile p) Resource.memoryEnd 0 s)
    (guard : AvoidsUART (compile p) s) (rel : Rel GP_VA Resource.memoryEnd s t)
    (init : Corresponds m t) (ev : Eval p s u c) :
    ∃ v b n, SRun (compile p) Resource.memoryEnd 0 s (compile p).length u c n ∧
      Observes u v b ∧ RamHalt (compilerImage xs).data.toList t m
        (start (compile p) (compile p).length) v b n := by
  obtain ⟨v, n, path, final, P, dec, run, halt⟩ := payload_sound ok size safe rel ev
  rw [decode_image ok size] at dec; cases dec
  obtain ⟨b, ram, mem⟩ := realize run (lowering_mapped (target := v) ok rel path guard) init
  exact ⟨v, b, n, path, observes final mem, _, decode_image ok size, ram, halt⟩

/-- Every physical halt, not just the witness chosen by the forward proof,
yields a terminating source evaluation and the same register and RAM values. -/
theorem physical_complete {p xs s t m pc v b n} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (wf : AsmWF p)
    (safe : ReachableSafe (compile p) Resource.memoryEnd 0 s) (guard : AvoidsUART (compile p) s)
    (rel : Rel GP_VA Resource.memoryEnd s t) (init : Corresponds m t)
    (done : RamHalt (compilerImage xs).data.toList t m pc v b n) :
    pc = (start (compile p) (compile p).length : Int) ∧
    ∃ u c, Eval p s u c ∧ SRun (compile p) Resource.memoryEnd 0 s (compile p).length u c n ∧
      Observes u v b := by
  obtain ⟨P, dec, ram, halt⟩ := done
  rw [decode_image ok size] at dec; cases dec
  obtain ⟨run, mem⟩ := ram_reflect ok rel safe guard init ram
  obtain ⟨stop, u, c, ev, path, final⟩ := payload_complete ok size wf safe rel
    ⟨_, decode_image ok size, run, halt⟩
  exact ⟨stop, u, c, ev, path, observes final mem⟩

/-- This is equivalence of termination, not a requirement that a program
terminate. In particular, an infinite loop cannot spuriously reach ECALL. -/
theorem physical_halts_iff {p xs s t m} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (wf : AsmWF p)
    (safe : ReachableSafe (compile p) Resource.memoryEnd 0 s) (guard : AvoidsUART (compile p) s)
    (rel : Rel GP_VA Resource.memoryEnd s t) (init : Corresponds m t) :
    (∃ pc v b n, RamHalt (compilerImage xs).data.toList t m pc v b n) ↔ ∃ u c, Eval p s u c := by
  constructor
  · rintro ⟨_, _, _, _, done⟩
    obtain ⟨_, u, c, ev, _⟩ := physical_complete ok size wf safe guard rel init done
    exact ⟨u, c, ev⟩
  · rintro ⟨_, _, ev⟩
    obtain ⟨v, b, n, _, _, halt⟩ := physical_sound ok size safe guard rel init ev
    exact ⟨_, v, b, n, halt⟩

/-- The actual boot and monitor execution surrounding any observed
terminating RAM trace. No bound on the starting retired counter. -/
theorem physical_boot {p xs text m} {pc : Nat} {v b n} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (small : ∀ x ∈ text, x < 2^64)
    (safe : ReachableSafe (compile p) Resource.memoryEnd 0 (initialForm text))
    (guard : AvoidsUART (compile p) (initialForm text)) (init : Corresponds m (initialTarget text))
    (done : RamHalt (compilerImage xs).data.toList (initialTarget text) m (pc : Int) v b n)
    (counter : Nat) : ApplicationBoot (compilerImage xs).data.toList text counter pc n v := by
  obtain ⟨P, dec, ram, halt⟩ := done
  rw [decode_image ok size] at dec; cases dec
  have run := (ram_reflect ok (initial_rel _ small) safe guard init ram).1
  exact application_boot size run halt (decode_image ok size) counter

/-- End-to-end file property. The input RAM, application data and initial
counter are chosen *after* the file. A client need not supply decoder or
lowering witnesses, a retirement budget, or a final correspondence. -/
structure Application (p : Stmt) (file : Artifact.Bytes) : Prop where
  layout : FaithfulTranslation (compile p) file
  forward : ∀ {text m u c}, (∀ x ∈ text, x < 2^64) →
    Corresponds m (initialTarget text) →
    ReachableSafe (compile p) Resource.memoryEnd 0 (initialForm text) →
    AvoidsUART (compile p) (initialForm text) → Eval p (initialForm text) u c →
    ∃ v b n, SRun (compile p) Resource.memoryEnd 0 (initialForm text) (compile p).length u c n ∧
      Observes u v b ∧ RamHalt file (initialTarget text) m (start (compile p) (compile p).length) v b n ∧
      ∀ counter, ApplicationBoot file text counter (start (compile p) (compile p).length) n v
  backward : ∀ {s t m pc v b n}, AsmWF p → Rel GP_VA Resource.memoryEnd s t → Corresponds m t →
    ReachableSafe (compile p) Resource.memoryEnd 0 s → AvoidsUART (compile p) s →
    RamHalt file t m pc v b n → pc = (start (compile p) (compile p).length : Int) ∧
      ∃ u c, Eval p s u c ∧ SRun (compile p) Resource.memoryEnd 0 s (compile p).length u c n ∧
        Observes u v b

theorem application_correct {p xs} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) : Application p (compilerImage xs).data.toList := by
  refine ⟨faithful_image ok size, ?_, ?_⟩
  · intro text m u c small init safe guard ev
    obtain ⟨v, b, n, path, out, done⟩ := physical_sound ok size safe guard (initial_rel _ small) init ev
    exact ⟨v, b, n, path, out, done, physical_boot ok size small safe guard init done⟩
  · intro s t m pc v b n wf rel init safe guard done
    exact physical_complete ok size wf safe guard rel init done

end FormLang.Stage2.NativeBootstrap
