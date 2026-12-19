import FormLang.Stage2.NativeFetch
import FormLang.Stage2.NativeApplication
import FormLang.Stage2.NativeLiveRun
import FormLang.Stage2.NativeTrapRunBoot

namespace FormLang.Machine.RVScalar
open Isa Backend.Rv64 Stage2 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch Stage2.NativeTrapRun

/-- Check the complete ELF, including headers, boot and padding. -/
def accept (C : List FormLang.Isa.Instr) (file : ByteArray) : Bool :=
  file.size ≤ 0xf1000 && match lowerA C with
    | .error _ => false
    | .ok xs => xs.length * 4 ≤ 0xec000 && file.data == (compilerImage xs).data

theorem accepted {C file} (h : accept C file = true) :
    file.size ≤ 0xf1000 ∧ ∃ xs, lowerA C = .ok xs ∧ xs.length * 4 ≤ 0xec000 ∧
      file = compilerImage xs := by
  unfold accept at h
  cases e : lowerA C with
  | error => simp [e] at h
  | ok xs =>
    simp [e] at h
    exact ⟨h.1, xs, rfl, h.2.1, congrArg ByteArray.mk h.2.2⟩

/-- Installation starts with arbitrary surrounding RAM. -/
theorem install {C file} (h : accept C file = true) (text : List Nat)
    (m : Bytes) (counter : Nat) :
    ∃ xs t, lowerA C = .ok xs ∧ Installed xs file.data.toList text
      (place file.data.toList m) counter t := by
  obtain ⟨_, xs, ok, size, rfl⟩ := accepted h
  obtain ⟨img, t, eq, boot⟩ := production ok size text m counter
  rw [production_image ok size] at eq
  rw [← Except.ok.inj eq] at boot
  exact ⟨xs, t, ok, boot⟩

-- Specialize NativeBackward's private prefix induction directly to ISA rows.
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
      rw [Isa.fetch, ite_eq_left lo, List.getElem?_eq_getElem lt]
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

/-- The observation runs reset and fetches instructions from the placed bytes.
No decoder, translation witness or source state is supplied by the observer. -/
def Stops (file : ByteArray) (text : List Nat) (m : Bytes) (counter : Nat)
    (q : Int) (v : RSt) (b : Bytes) (n : Nat) : Prop :=
  let ram := place file.data.toList m
  ∃ t, coldStart text ram counter = some t ∧ Halt t t.cpu ram q v b n

theorem stops_iff {C file text m counter q v b n} (h : accept C file = true) :
    Stops file text m counter q v b n ↔ RamHalt file.data.toList (initialTarget text)
      (place file.data.toList m) q v b n := by
  obtain ⟨_, t, _, boot⟩ := install h text m counter
  constructor
  · rintro ⟨t', eq, halt⟩
    have e := Option.some.inj (eq.symm.trans boot.start)
    subst t'
    exact boot.halts.mp halt
  · exact fun halt => ⟨t, boot.start, boot.halts.mpr halt⟩

/-- Arbitrary ISA rows. SRun checks safety only on the actual path. -/
theorem forward {C file text m u c n} (h : accept C file = true)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text))
    (guard : AvoidsUART C (initialForm text))
    (path : SRun C Resource.memoryEnd 0 (initialForm text) C.length u c n) :
    ∃ v b, Observes u v b ∧ ∀ counter, Stops file text m counter (start C C.length) v b n := by
  obtain ⟨_, xs, ok, size, rfl⟩ := accepted h
  have rel := initial_rel _ small
  obtain ⟨_, v, run, final, halt⟩ := lowerA_correct ok path rel
  obtain ⟨b, ram, mem⟩ := realize (decoded_steps run) (lowering_mapped ok rel path guard) init
  exact ⟨v, b, observes final mem, fun _ => (stops_iff h).mpr
    ⟨_, decode_image ok size, ram, fetch_map_ecall halt⟩⟩

/-- Every observed halt recovers an ISA path with the exact dynamic RV count.
ReachableSafe excludes overflowing natural-number ADD and out-of-window RAM
accesses, not unreachable rows. AvoidsUART excludes device accesses. The
coherence, isolation and privilege assumptions of NativeFetchBytes apply.
This is a payload ECALL result, not a guarantee of trap delivery or shutdown. -/
theorem backward {C file text m counter q v b n} (h : accept C file = true)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text))
    (guard : AvoidsUART C (initialForm text))
    (safe : ReachableSafe C Resource.memoryEnd 0 (initialForm text))
    (done : Stops file text m counter q v b n) :
    q = (start C C.length : Int) ∧ ∃ u c,
      SRun C Resource.memoryEnd 0 (initialForm text) C.length u c n ∧ Observes u v b := by
  obtain ⟨_, xs, ok, size, rfl⟩ := accepted h
  obtain ⟨P, dec, ram, halt⟩ := (stops_iff h).mp done
  rw [decode_image ok size] at dec
  cases dec
  have rel := initial_rel _ small
  obtain ⟨run, mem⟩ := ram_reflect ok rel safe guard init ram
  obtain ⟨eq, u, c, path, final⟩ := recover ok (faithful_image ok size)
    (by decide : (0 : Int) ≤ 0) (by omega) safe rel (by simpa [start] using run) halt
  exact ⟨eq, u, c, path, observes final mem⟩

end FormLang.Machine.RVScalar
