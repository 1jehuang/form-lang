import FormLang.Sys.Release
import FormLang.Stage2.HostPacking
import FormLang.Experiments.ReleaseAdd

/-! Verification only: eight-byte words and the register-only ADD policy. -/
namespace FormLang.Experiments.ReleaseSurfaces
open FormLang Isa Stage2 Sys

private theorem unique {p q : List Instr} {a : Runtime.Artifact}
    (hp : HostPacking.pack 8 (assemble p) = some a)
    (hq : HostPacking.pack 8 (assemble q) = some a) : p = q := by
  have len : (assemble p).length = (assemble q).length := by
    have := (HostPacking.pack_length hp).symm.trans (HostPacking.pack_length hq)
    omega
  have eq := HostPacking.unpack_pack hp
  rw [len, HostPacking.unpack_pack hq] at eq
  exact Option.some.inj ((decode_assemble p).symm.trans
    ((congrArg decodeAll eq.symm).trans (decode_assemble q)))

theorem admission (code : List Instr) :
    (∃ a, HostPacking.pack 8 (assemble code) = some a ∧ Runtime.Released ReleaseAdd.policy a) ↔
    code = asm! { add 2, 0, 1; } ∨ code = asm! { add 2, 1, 0; } := by
  constructor
  · rintro ⟨a, hp, ha⟩
    rcases (ReleaseAdd.admission a).mp ha with rfl | rfl
    · exact .inl (unique hp rfl)
    · exact .inr (unique hp rfl)
  · rintro (rfl | rfl)
    · exact ⟨_, rfl, ReleaseAdd.certificate⟩
    · exact ⟨_, rfl, ReleaseAdd.swappedCertificate⟩

theorem generated (m : Sys α) (base : Nat) :
    (∃ a, HostPacking.pack 8 (assemble (compile (gen m base))) = some a ∧
      Runtime.Released ReleaseAdd.policy a) ↔
    compile (gen m base) = asm! { add 2, 0, 1; } ∨
    compile (gen m base) = asm! { add 2, 1, 0; } := admission _

theorem sameBytes :
    HostPacking.pack 8 (assemble (compile (gen (Sys.add (arg 0) (arg 1)) 2))) = some ReleaseAdd.bytes ∧
    HostPacking.pack 8 (assemble (compile (gen (asm (asm! { add 2, 0, 1; })) 2))) = some ReleaseAdd.bytes ∧
    Runtime.Released ReleaseAdd.policy ReleaseAdd.bytes := ⟨rfl, rfl, ReleaseAdd.certificate⟩

def low (s : MSt) : ReleaseAdd.Regs :=
  (UInt64.ofNat (s.regs 0), UInt64.ofNat (s.regs 1), UInt64.ofNat (s.regs 2))

theorem low_add (s : MSt) :
    low (execB (.add 2 0 1) s) = ReleaseAdd.run [(false,true)] (low s) := by
  simp [low, execB, upd, ReleaseAdd.run, ReleaseAdd.source, UInt64.ofNat_add]

end FormLang.Experiments.ReleaseSurfaces
