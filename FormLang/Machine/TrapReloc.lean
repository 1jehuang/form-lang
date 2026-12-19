import FormLang.Machine.TrapStart
import FormLang.Machine.BootLong
import FormLang.Machine.BootElf

namespace FormLang.Machine.TrapReloc
open BootTables

def jump (f : Image) (pc : Nat) : Option Int := do
  guard (f[index pc]? == some 0xe9)
  return (↑(pc+5) : Int) + signed 4 (← readLE f (pc+1) 4)

def block (f : Image) (base disp : Nat) (bs : List UInt8) : Bool :=
  (List.range bs.length).all fun i =>
    f[4096 + (base+i)]?.isSome &&
    (decide (disp ≤ i ∧ i < disp+4) || f[4096 + (base+i)]? == bs[i]?)

def accept (f : Array UInt8) (trapPC haltPC : Nat) : Bool :=
  block f 0x48d 44 TrapReturn.signature && block f 0x20b 6 TrapStart.fatalBytes &&
  decide (BootLong.target f 0x1004b8 = some (↑trapPC)) &&
  decide (jump f 0x100210 = some (↑haltPC))

variable {f : Image} {t h b d : Nat} {bs : List UInt8}

theorem checked (ok : accept f t h = true) :
    ((block f 0x48d 44 TrapReturn.signature = true ∧ block f 0x20b 6 TrapStart.fatalBytes = true) ∧
    BootLong.target f 0x1004b8 = some (↑t)) ∧ jump f 0x100210 = some (↑h) := by
  simpa only [accept, Bool.and_eq_true, decide_eq_true_eq] using ok

theorem bytes (ok : block f b d bs = true) (i : Nat) (hi : i < bs.length) :
    4096 + (b+i) < f.size ∧
    (¬ (d ≤ i ∧ i < d+4) → f[4096 + (b+i)]? = some bs[i]) := by
  have a := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp [hi] at a
  exact ⟨a.1, a.2.resolve_left⟩

theorem loaded (ok : block f b d bs = true) (elf : BootElf.accept f = true)
    (before : Nat → Nat) (i : Nat) (hi : i < bs.length) (ht : b+i < BootElf.textSize f) :
    ∃ x : UInt8, f[4096 + (b+i)]? = some x ∧
      BootElf.load f before (0x100000 + (b+i)) = x.toNat ∧
      (¬ (d ≤ i ∧ i < d+4) → x = bs[i]) := by
  obtain ⟨bound, eq⟩ := bytes ok i hi
  refine ⟨_, getElem?_pos f _ bound, ?_, fun hn => Option.some.inj ((getElem?_pos f _ bound).symm.trans (eq hn))⟩
  rw [BootElf.text elf before ht, getElem?_pos f _ bound]; rfl

private theorem exactBlock (all : ∀ i, (hi : i < bs.length) →
    f[4096+b+i]? = some bs[i]) : block f b d bs = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  simp [← Nat.add_assoc, all i lt, lt]

set_option maxRecDepth 2048 in
theorem canonical (r : TrapReturn.accept f = true)
    (j : TrapStart.matchesAt f 0x120b TrapStart.fatalBytes = true) :
    accept f 0x1012de 0x1005e3 = true := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨exactBlock (TrapReturn.fetched r), exactBlock (TrapStart.bytes j)⟩, ?_⟩, ?_⟩
  · simp only [BootLong.target, readLE]
    erw [TrapReturn.fetched r 43 (by decide), TrapReturn.fetched r 47 (by decide),
      TrapReturn.fetched r 46 (by decide), TrapReturn.fetched r 45 (by decide),
      TrapReturn.fetched r 44 (by decide)]
    decide
  · simp only [jump, readLE]
    erw [TrapStart.bytes j 5 (by decide), TrapStart.bytes j 9 (by decide),
      TrapStart.bytes j 8 (by decide), TrapStart.bytes j 7 (by decide), TrapStart.bytes j 6 (by decide)]
    decide

end FormLang.Machine.TrapReloc
