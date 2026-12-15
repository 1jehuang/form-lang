import FormLang.Backward
import FormLang.Stage2.NativeTranslation

/-! Every ECALL reached in the decoded ordinary scalar payload comes from
an actual source evaluation, under the same dynamic safety condition as
forward simulation and the source-level inline assembly confinement rule.
No source termination or bound on the number of loop iterations is assumed. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

/-- A finite prefix cannot step past an ECALL in another execution. -/
private theorem consume {P a b e t u v k n} (prefixRun : RSteps P a t b u k)
    (whole : RSteps P a t e v n) (halt : fetchR P e = some .ecall) :
    ∃ m, n = k + m ∧ RSteps P b u e v m := by
  induction prefixRun generalizing n with
  | refl => exact ⟨_, (Nat.zero_add _).symm, whole⟩
  | step hf hn _ ih =>
    cases whole with
    | refl => rw [halt] at hf; cases hf; cases hn
    | step hf' hn' rest =>
      rw [hf] at hf'; cases hf'
      rw [hn] at hn'; cases hn'
      obtain ⟨m, eq, suffixRun⟩ := ih rest
      exact ⟨m, by omega, suffixRun⟩

/-- There is only one observable stopping PC, state and retirement count
for a given input, even if the two runs were obtained independently. -/
theorem halt_unique {P a b e t u v k n} (first : RSteps P a t b u k)
    (stop : fetchR P b = some .ecall) (second : RSteps P a t e v n)
    (halt : fetchR P e = some .ecall) : e = b ∧ v = u ∧ n = k := by
  obtain ⟨_, len, tail⟩ := consume first second halt
  cases tail with
  | refl => exact ⟨rfl, rfl, len⟩
  | step hf hn _ => rw [stop] at hf; cases hf; cases hn

private theorem nonempty_expansion {C file pc i} (f : FaithfulTranslation C file)
    (read : fetch C pc = some i) : 0 < rvLen i := by
  obtain ⟨_, lt, idx⟩ := fetch_some read
  rw [List.getElem?_eq_getElem lt] at idx
  cases idx
  obtain ⟨_, _, _, layout⟩ := f
  obtain ⟨_, ok, lo, _⟩ := layout _ lt
  rwa [lowerI_len ok] at lo

/-- Peel one *entire* lowered instruction at a time. The induction measure is
retirements remaining, so even paths revisiting the same PC are covered. -/
private theorem recover {C xs file gp N} (ok : lowerA C = .ok xs)
    (f : FaithfulTranslation C file) {pc : Int} {s t e v n}
    (lo : 0 ≤ pc) (hi : pc ≤ C.length) (safe : ReachableSafe C N pc s)
    (rel : Rel gp N s t)
    (run : RSteps (xs.map NativeDecode.canonical) (start C pc.toNat) t e v n)
    (halt : fetchR (xs.map NativeDecode.canonical) e = some .ecall) :
    e = (start C C.length : Int) ∧
    ∃ u c, SRun C N pc s C.length u c n ∧ Rel gp N u v := by
  induction n using Nat.strongRecOn generalizing pc s t with
  | ind n ih =>
    by_cases done : pc = C.length
    · subst pc
      rw [Int.toNat_natCast] at run
      obtain ⟨rfl, rfl, rfl⟩ := halt_unique .refl (fetch_map_ecall (sim_halt ok)) run halt
      exact ⟨rfl, _, _, .refl, rel⟩
    have lt : pc.toNat < C.length := by omega
    have read : fetch C pc = some C[pc.toNat] := by
      rw [fetch, ite_eq_left lo, List.getElem?_eq_getElem lt]
    obtain ⟨q, y, c, step⟩ := show ∃ q y c, stepI C[pc.toNat] pc s = (q,y,c) from
      ⟨_, _, _, rfl⟩
    have guarded := safe .refl read
    have one := SRun.step read step guarded (.refl (N := N))
    obtain ⟨t', head, rel', lo', hi'⟩ := sim ok one t lo hi rel
    obtain ⟨m, len, tail⟩ := consume (decoded_steps head) run halt
    have less : m < n := by have := nonempty_expansion f read; omega
    have rest : ReachableSafe C N q y := fun path next => safe (.step read step path) next
    obtain ⟨endPC, u, c', source, final⟩ := ih m less lo' hi' rest rel' tail
    exact ⟨endPC, u, c+c', by rw [len, Nat.add_zero]; exact .step read step guarded source, final⟩

/-- The consumer must read instructions from the supplied ELF. No source or
compiler state is part of this observation. -/
def PayloadHalt (file : Artifact.Bytes) (t : RSt) (pc : Int) (v : RSt) (n : Nat) : Prop :=
  ∃ P, decodePayload file = some P ∧ RSteps P 0 t pc v n ∧ fetchR P pc = some .ecall

/-- Every decoded halt recovers a source evaluation, the same resource cost
as its Form ISA execution and an exact dynamic count for its RV64 expansion. -/
theorem payload_complete {p xs gp N s t pc v n} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (wf : AsmWF p)
    (safe : ReachableSafe (compile p) N 0 s) (rel : Rel gp N s t)
    (observed : PayloadHalt (compilerImage xs).data.toList t pc v n) :
    pc = (start (compile p) (compile p).length : Int) ∧
    ∃ u c, Eval p s u c ∧ SRun (compile p) N 0 s (compile p).length u c n ∧ Rel gp N u v := by
  obtain ⟨P, dec, run, halt⟩ := observed
  rw [decode_image ok size] at dec; cases dec
  obtain ⟨endPC, u, c, path, final⟩ := recover ok (faithful_image ok size)
    (by decide : (0 : Int) ≤ 0) (by omega) safe rel (by simpa [start] using run) halt
  exact ⟨endPC, u, c, compile_complete wf path.toSteps, path, final⟩

/-- Exact forward result for any source evaluation, including control flow.
This direction alone does not require the assembly confinement hypothesis. -/
theorem payload_sound {p xs gp N s t u c} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (safe : ReachableSafe (compile p) N 0 s)
    (rel : Rel gp N s t) (ev : Eval p s u c) :
    ∃ v n, SRun (compile p) N 0 s (compile p).length u c n ∧ Rel gp N u v ∧
      PayloadHalt (compilerImage xs).data.toList t (start (compile p) (compile p).length) v n := by
  obtain ⟨n, path⟩ := SRun.of_fetched (source_to_binary ev 0) safe
  obtain ⟨_, v, run, final, halt⟩ := lowerA_correct ok path rel
  exact ⟨v, n, path, final, _, decode_image ok size, decoded_steps run, fetch_map_ecall halt⟩

/-- In particular a divergent source cannot acquire a spurious ECALL. -/
theorem payload_halts_iff {p xs gp N s t} (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) (wf : AsmWF p)
    (safe : ReachableSafe (compile p) N 0 s) (rel : Rel gp N s t) :
    (∃ pc v n, PayloadHalt (compilerImage xs).data.toList t pc v n) ↔ ∃ u c, Eval p s u c := by
  constructor
  · rintro ⟨_, _, _, observed⟩
    obtain ⟨u, c, ev, _⟩ := (payload_complete ok size wf safe rel observed).2
    exact ⟨u, c, ev⟩
  · rintro ⟨_, _, ev⟩
    obtain ⟨v, n, _, _, observed⟩ := payload_sound ok size safe rel ev
    exact ⟨_, v, n, observed⟩

end FormLang.Stage2.NativeBootstrap
