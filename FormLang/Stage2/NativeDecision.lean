import FormLang.Stage2.NativeDelivery

/-! A common observation on compiler return independent of CPU, proof jobs,
file requests and even successful compilation. The predicate describes both
cursors on frontend errors but does not erase a valid ISA on backend errors.
The table, all Form words and the complete ELF are available on success. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

structure Builds (cs : List Nat) (p : Stmt) (xs : List RInstr) : Prop where
  parsed : Front.parse cs = some p
  fit : Validated.WordsFit cs
  lower : lowerA (compile p) = .ok xs
  size : xs.length * 4 ≤ 0xec000

structure Compilation (cs : List Nat) (m : Nat → Nat) : Prop where
  refused : ¬Compiles cs → m (NativeElf.base-1) = 0
  cleared : ¬Admitted cs → m LENW = 0
  result : ∀ {p xs}, Builds cs p xs → Recorded (compile p) m ∧
    Commit m cs.length (compilerImage xs).data.toList

variable {cs : List Nat} {m other : Nat → Nat} {p : Stmt} {xs : List RInstr}

theorem Builds.compiles (h : Builds cs p xs) : Compiles cs :=
  ⟨p,h.parsed,h.fit,xs,h.lower,h.size⟩

theorem Builds.admitted (h : Builds cs p xs) : Admitted cs := ⟨by rw [h.parsed]; rfl,h.fit⟩

theorem Compiles.build (ok : Compiles cs) : ∃ p xs, Builds cs p xs := by
  obtain ⟨p,parsed,fit,xs,lower,size⟩ := ok
  exact ⟨p,xs,parsed,fit,lower,size⟩

theorem Compilation.success (ok : Builds cs p xs) (record : Recorded (compile p) m)
    (post : Commit m cs.length (compilerImage xs).data.toList) : Compilation cs m := by
  refine ⟨fun no => (no ok.compiles).elim,fun no => (no ok.admitted).elim,?_⟩
  intro q ys other
  cases Option.some.inj (ok.parsed.symm.trans other.parsed)
  cases Except.ok.inj (ok.lower.symm.trans other.lower)
  exact ⟨record,post⟩

theorem Compilation.failure (bad : ¬Compiles cs) (zero : m (NativeElf.base-1) = 0)
    (form : ¬Admitted cs → m LENW = 0) : Compilation cs m :=
  ⟨fun _ => zero,form,fun ok => (bad ok.compiles).elim⟩

theorem Compilation.none (h : Compilation cs m) (bad : ¬Compiles cs) :
    HostFile.candidate m cs.length = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro file yes
  have lo := (HostFile.candidate_exact.mp yes).2.1.1
  rw [h.refused bad] at lo
  exact Nat.not_lt_zero _ lo

theorem Compilation.candidate (h : Compilation cs m) (ok : Builds cs p xs) :
    HostFile.candidate m cs.length = some (compilerImage xs).data.toList :=
  HostFile.candidate_exact.mpr (h.result ok).2.valid

theorem Compilation.iff (h : Compilation cs m) {bs} :
    HostFile.candidate m cs.length = some bs ↔
      ∃ p xs, Builds cs p xs ∧ (compilerImage xs).data.toList = bs := by
  constructor
  · intro yes
    by_cases good : Compiles cs
    · obtain ⟨p,xs,b⟩ := good.build
      exact ⟨p,xs,b,Option.some.inj ((h.candidate b).symm.trans yes)⟩
    rw [h.none good] at yes; contradiction
  · rintro ⟨_,_,build,rfl⟩; exact h.candidate build

theorem Compilation.agree (a : Compilation cs m) (b : Compilation cs other) :
    HostFile.candidate m cs.length = HostFile.candidate other cs.length := by
  by_cases good : Compiles cs
  · obtain ⟨_,_,ok⟩ := good.build
    exact (a.candidate ok).trans (b.candidate ok).symm
  rw [a.none good,b.none good]

theorem Compilation.extraction {ram} (h : Compilation cs (ramCells ram)) :
    HostFile.candidate (ramCells ram) cs.length = NativeFileProtocol.extract (ramCells ram) cs.length := by
  by_cases good : Compiles cs
  · obtain ⟨_,_,ok⟩ := good.build
    exact (h.candidate ok).trans (h.result ok).2.extract.symm
  rw [h.none good,extract_cleared (h.refused good)]

/-- Any span-checked byte input, even malformed text and backend failures.
The postcondition is available in the same physical RAM as the execution. -/
theorem compile_decision {data frame} (span : Artifact.input data = some frame) :
    ∃ img v n, CompilerRun img data v n ∧ ∀ ram, NativePhysical.Corresponds ram v →
      Compilation (Artifact.codes data) (ramCells ram) := by
  by_cases good : Compiles (Artifact.codes data)
  · obtain ⟨p,xs,b⟩ := good.build
    obtain ⟨img,v,n,run,record,post,_⟩ := compile_dual span b.parsed b.fit b.lower b.size
    refine ⟨img,v,n,run,fun _ same => Compilation.success b (record.ram same) ?_⟩
    rw [Artifact.codes,List.length_map]
    exact post.ram same
  obtain ⟨img,v,n,run,zero,form⟩ := failure_delivered span good
  refine ⟨img,v,n,run,fun _ same => Compilation.failure good ?_ (fun bad => ?_)⟩
  · exact (same _ (by unfold NativeMapping.Mapped; decide)).trans zero
  · exact (same _ (by unfold NativeMapping.Mapped; decide)).trans (form bad)

end FormLang.Stage2.NativeBootstrap
