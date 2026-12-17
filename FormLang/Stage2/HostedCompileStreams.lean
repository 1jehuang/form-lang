import FormLang.Stage2.HostedCompileCompiled
import FormLang.Stage2.HostedCompileSimdFrame
import FormLang.Stage2.ProofVectorFrame

/-!
# The compiler streams read by slot 23

Every list here is determined by the returned compiler RAM, down to the
last absolute relocation table entry. The same views are used for the
scalar copy and the SIMD packet, with no agreement premise between them.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)
open LinuxSeed (verify)
open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}
open ProofSource (Plan)
open ProofGate (From Files)

variable {files : Files} {p : Plan} {u : St}
open NativeBootstrap (Recorded Commit compilerImage Builds isaSnapshot)
open NativePublication (formOK elfOK narrowOK)
open Backend.Rv64 (RInstr)

variable {ast : Isa.Stmt} {rv : List RInstr}

namespace Compiled
variable (c : Compiled p ws cs s g)
include c

theorem cursor : s.mem 18874367 = g 2097151 := c.guest 2097151 (by decide)
theorem endWord : s.mem 22020095 = g 5242879 := c.guest 5242879 (by decide)

theorem cell (base i : Nat) (small : base+i < 16777216) :
    s.mem (16777216 + base + i) = g (base+i) := by
  rw [Nat.add_assoc,c.guest _ small]

theorem width : Simd.width s = (isaSnapshot g).length :=
  (congrArg (fun n : Nat => n - 2097152) c.cursor).trans
    ((List.length_map _).trans (List.length_range)).symm

theorem limit : Simd.limit s = (ProofVector.raw g).length :=
  (congrArg (fun n : Nat => n - 5248000) c.endWord).trans (ProofVector.raw_length g).symm

theorem form (ok : formOK g cs.length) : Simd.FormOK s ∧ 4 ∣ Simd.width s := by
  have size : Simd.width s = g 2097151 - 2097152 := congrArg (fun n : Nat => n - 2097152) c.cursor
  have high : g 2097151 ≤ 2097152 + 4 * cs.length := ok.2.1
  have align : (g 2097151 - 2097152) % 4 = 0 := ok.2.2
  have len := c.n
  exact ⟨⟨Nat.le_trans ok.1 (Nat.le_of_eq c.cursor.symm),by omega⟩, by rw [size]; exact Nat.dvd_of_mod_eq_zero align⟩

theorem rows (ok : Simd.FormOK s) : Simd.rows s = isaSnapshot g := by
  have cap := c.input.bound
  have width := ok.bound
  have data : At s.mem 18874368 (isaSnapshot g) := by
    intro i hi
    have small := Nat.lt_of_lt_of_eq hi c.width.symm
    simp only [isaSnapshot,List.getElem_map,List.getElem_range]
    exact c.cell 2097152 i (by omega)
  rw [Simd.rows,c.width,read_eq data]

theorem table (ok : Simd.FormOK s) : Simd.table s = ProofVector.table g := by
  have cap := c.input.bound
  have width := ok.bound
  have size : (ProofVector.table g).length = Simd.entries s := by
    exact ((List.length_map _).trans List.length_range).trans
      (congrArg (fun n : Nat => (n - 2097152) / 4 + 1) c.cursor.symm)
  have data : At s.mem 20971520 (ProofVector.table g) := by
    intro i hi
    have bound := hi
    rw [size,Simd.entries] at bound
    simp only [ProofVector.table,List.getElem_map,List.getElem_range]
    exact c.cell 4194304 i (by omega)
  rw [Simd.table,← size,read_eq data]

theorem payload (ok : elfOK g) : Simd.payload s = ProofVector.raw g := by
  have stop : g 5242879 ≤ 5489664 := ok.2
  have data : At s.mem 22025216 (ProofVector.raw g) := by
    intro i hi
    rw [ProofVector.raw_at hi]
    rw [ProofVector.raw_length] at hi
    exact c.cell 5248000 i (by omega)
  rw [Simd.payload,c.limit,read_eq data]

theorem packet (ok : Simd.FormOK s) (elf : elfOK g) :
    Simd.packetWords s = ProofVector.packet ws g := by
  rw [Simd.packetWords,c.split,c.plan,c.rows ok,c.payload elf,c.table ok,c.width,c.limit]
  rfl

theorem scalar_elf (ok : elfOK g) : Candidate.elf (Simd.scalar s) = NativePublication.words g := by
  have stop : g 5242879 ≤ 5489664 := ok.2
  have endEq := (Simd.scalar_frame s 22020095 (by decide)).trans c.endWord
  have size : (NativePublication.words g).length = Candidate.elfLen (Simd.scalar s) :=
    ((List.length_map _).trans List.length_range).trans
      (congrArg (fun n : Nat => n - 5242880) endEq.symm)
  have data : At (Simd.scalar s).mem 22020096 (NativePublication.words g) := by
    intro i hi
    have room : i < g 5242879 - 5242880 := Nat.lt_of_lt_of_eq hi ((List.length_map _).trans List.length_range)
    simp only [NativePublication.words,List.getElem_map,List.getElem_range]
    rw [Simd.scalar_frame _ _ (by omega)]
    exact c.cell 5242880 i (by omega)
  rw [Candidate.elf,← size,read_eq data]

theorem scalar_valid (ok : elfOK g) (fit : narrowOK g) : Candidate.Valid (Simd.scalar s) := by
  have endEq := (Simd.scalar_frame s 22020095 (by decide)).trans c.endWord
  refine ⟨endEq.symm ▸ (show 5248000 < g 5242879 from ok.1),
    endEq.symm ▸ (show g 5242879 ≤ 5489664 from ok.2),?_⟩
  intro i hi
  have room : i < g 5242879 - 5242880 := Nat.lt_of_lt_of_eq hi
    (congrArg (fun n : Nat => n - 5242880) endEq)
  have stop : g 5242879 ≤ 5489664 := ok.2
  rw [Simd.scalar_frame _ _ (by omega),show s.mem (22020096+i) = g (5242880+i) from
    c.cell 5242880 i (by omega)]
  have small := (NativePublication.narrowOK_iff g).mp fit (5242880+i) (by change 5242880 ≤ _; omega)
    (by change 5242880+i < g 5242879; omega)
  exact Nat.le_of_lt_succ small

end Compiled
end FormLang.Stage2.HostedCompile
