import FormLang.Machine.RVPhysical
namespace FormLang.Machine.RVBack
open Isa Backend.Rv64 Stage2 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch
open Stage2.NativeTrapRun Stage2.NativeDecode Stage2.NativeMapping
open RVPhysical (Run)
private theorem nonempty_expansion {C file pc i} (f : FaithfulTranslation C file)
    (read : fetch C pc = some i) : 0 < rvLen i := by
  obtain ⟨_, lt, idx⟩ := fetch_some read
  rw [List.getElem?_eq_getElem lt] at idx
  cases idx
  obtain ⟨_, _, _, layout⟩ := f
  obtain ⟨_, ok, lo, _⟩ := layout _ lt
  rwa [lowerI_len ok] at lo

/-- Only ordinary rows reachable under modular semantics carry obligations. -/
def Defined (C : List Instr) (p : Int) (s : MSt) : Prop :=
  ∀ {q u n i}, Run C Resource.memoryEnd p s q u n → fetch C q = some i →
    RVWrap.ordinary i = true → Safe Resource.memoryEnd i u ∧ ramGuard i u = true

private theorem progress {C p s i} (safe : Defined C p s) (read : fetch C p = some i) :
    ∃ q u, RVWrap.Step Resource.memoryEnd i p s q u ∧ ramGuard i s = true := by
  by_cases h : RVWrap.ordinary i = true
  · obtain ⟨a,b⟩ := safe .refl read h
    exact ⟨_,_,.normal h a rfl,b⟩
  · cases i with
    | basic b => cases b <;> try exact (h rfl).elim
                 exact ⟨_,_,.add,rfl⟩
    | _ => exact (h rfl).elim

private theorem recover {C xs file} (ok : lowerA C = .ok xs)
    (f : FaithfulTranslation C file) {pc : Int} {s t m e v b n}
    (lo : 0 ≤ pc) (hi : pc ≤ C.length) (safe : Defined C pc s)
    (rel : Rel GP_VA Resource.memoryEnd s t) (mem : Corresponds m t)
    (run : RamRun (xs.map canonical) (start C pc.toNat) t m e v b n)
    (halt : fetchR (xs.map canonical) e = some .ecall) :
    e = (start C C.length : Int) ∧
    ∃ u, Run C Resource.memoryEnd pc s C.length u n ∧ Observes u v b := by
  induction n using Nat.strongRecOn generalizing pc s t m with
  | ind n ih =>
    by_cases done : pc = C.length
    · subst pc
      rw [Int.toNat_natCast] at run
      obtain ⟨rfl,rfl,rfl,rfl⟩ := run.unique_halted .refl halt (fetch_map_ecall (sim_halt ok))
      exact ⟨rfl,_,.refl,observes rel mem⟩
    have lt : pc.toNat < C.length := by omega
    have read : fetch C pc = some C[pc.toNat] := by
      rw [Isa.fetch, ite_eq_left lo, List.getElem?_eq_getElem lt]
    obtain ⟨q,u,st,g⟩ := progress safe read
    obtain ⟨_,_,_,lo',hi'⟩ := st.simulate ok read rel
    obtain ⟨w,d,front,r',m'⟩ := (Run.step read st g .refl).physical ok rel mem
    rw [Nat.add_zero] at front
    have pos := nonempty_expansion f read
    have le : rvLen C[pc.toNat] ≤ n := by
      by_cases h : rvLen C[pc.toNat] ≤ n
      · exact h
      have tail := run.suffix front (by omega)
      generalize he : rvLen C[pc.toNat] - n = k at tail
      cases tail with
      | refl => omega
      | step hf hn _ _ => rw [halt] at hf; cases hf; cases hn
    have safe' : Defined C q u := fun path => safe (.step read st g path)
    obtain ⟨eq,y,path,out⟩ := ih (n - rvLen C[pc.toNat]) (by omega) lo' hi' safe' r' m' (front.suffix run le)
    exact ⟨eq,y,by simpa [Nat.add_sub_of_le le] using Run.step read st g path,out⟩

theorem backward {C file text m counter q v b n} (h : RVScalar.accept C file = true)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text))
    (safe : Defined C 0 (initialForm text))
    (done : RVScalar.Stops file text m counter q v b n) :
    q = (start C C.length : Int) ∧ ∃ u,
      Run C Resource.memoryEnd 0 (initialForm text) C.length u n ∧ Observes u v b := by
  obtain ⟨_, xs, ok, size, rfl⟩ := RVScalar.accepted h
  obtain ⟨P, dec, ram, halt⟩ := (RVScalar.stops_iff h).mp done
  rw [decode_image ok size] at dec
  cases dec
  exact recover ok (faithful_image ok size) (by decide : (0 : Int) ≤ 0) (by omega)
    safe (initial_rel _ small) init (by simpa [start] using ram) halt

/-- No source exit at any retirement count rules out every payload stop. -/
theorem no_false_termination {C file text m} (h : RVScalar.accept C file = true)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text))
    (safe : Defined C 0 (initialForm text))
    (never : ∀ u n, ¬ Run C Resource.memoryEnd 0 (initialForm text) C.length u n) :
    ∀ counter q v b n, ¬ RVScalar.Stops file text m counter q v b n := by
  intro counter q v b n done
  obtain ⟨_,u,path,_⟩ := backward h small init safe done
  exact never u n path

end FormLang.Machine.RVBack
