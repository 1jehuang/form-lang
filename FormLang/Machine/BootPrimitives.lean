import FormLang.Machine.Kernel

namespace FormLang.Machine.BootPrimitives
open Proc

private theorem point {f : File} {s n q : Nat} (lo : s ≤ q) (hi : q < s+n) :
    (f.extract s (s+n))[q-s]? = f[q]? := by
  rw [Array.getElem?_extract, Nat.add_sub_of_le lo]
  split
  · rfl
  · symm; apply Array.getElem?_eq_none; omega

private inductive Part where
  | mem (h : RawMemory.Helper)
  | ctrl (b : RawControl.Block)
  | console | entropy

private def span (r : Raw) : Part → Nat × Nat
  | .mem h => (RawMemory.offset r.compact h, h.bytes.size)
  | .ctrl b => (RawControl.pc r.idle r.flush b - 0xff000, (RawControl.bytes b).size)
  | .console => (r.emit - 0xff000, RawConsole.bytes.size)
  | .entropy => (r.entropy - 0xff000, 74)

private def live (r : Raw) : Part → Bool
  | .mem h => (RawMemory.helpers r.compact).contains h
  | .ctrl b => !(b == .flush && r.flush == 0)
  | _ => true

private def parts (r : Raw) : List Part :=
  [.mem .kCopy] ++ (if r.compact then [] else [.mem .kZero]) ++
  [.mem .kFill, .console, .ctrl .idle, .ctrl .setGS, .ctrl .getGS, .ctrl .setFS,
   .ctrl .writeBase, .ctrl .getFS, .ctrl .clock, .ctrl .join, .ctrl .fault,
   .ctrl .root, .ctrl .invalidate, .mem .kPrefix] ++
  (if r.compact then [] else [.mem .kVacant]) ++ [.mem .kSetWords] ++
  (if r.compact then [] else [.ctrl .flush]) ++
  [.ctrl .switchRoot, .ctrl .save, .ctrl .load, .entropy]

private def covers (r : Raw) (stop : Nat) : Nat → List Part → Bool
  | x, [] => decide (stop ≤ x)
  | x, t :: ts => live r t && decide ((span r t).1 ≤ x) &&
      covers r stop ((span r t).1 + (span r t).2) ts

private theorem complete (r : Raw) : covers r (r.base - 0xff000) 0x15a2 (parts r) = true := by
  obtain ⟨c⟩ := r
  cases c <;> decide

private theorem locate {r : Raw} {stop x q : Nat} {ts : List Part}
    (ok : covers r stop x ts = true) (lo : x ≤ q) (hi : q < stop) :
    ∃ t, live r t = true ∧ (span r t).1 ≤ q ∧ q < (span r t).1 + (span r t).2 := by
  induction ts generalizing x with
  | nil => simp [covers] at ok; omega
  | cons t ts ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases Nat.lt_or_ge q ((span r t).1 + (span r t).2) with lt | ge
    · exact ⟨t, ok.1.1, Nat.le_trans ok.1.2 lo, lt⟩
    · exact ih ok.2 ge

private def valid (f : File) (r : Raw) :=
  RawMemory.check f r.compact = true ∧ RawControl.accept f r.idle r.flush = true ∧
  RawConsole.accept f r.emit = true ∧ RawEntropy.accept f r.entropy = true

private theorem chunk {f g : File} {r : Raw} (a : valid f r) (b : valid g r)
    (t : Part) (h : live r t = true) :
    f.extract (span r t).1 ((span r t).1 + (span r t).2) =
    g.extract (span r t).1 ((span r t).1 + (span r t).2) := by
  cases t with
  | mem m =>
    have u := a.1
    have v := b.1
    simp only [RawMemory.check, List.all_eq_true, beq_iff_eq] at u v
    simp [live] at h
    exact (u m h).trans (v m h).symm
  | ctrl c =>
    have present : c = .flush → r.flush ≠ 0 := by
      intro eq
      subst c
      simpa [live] using h
    exact (RawControl.decoded a.2.1 c present).trans (RawControl.decoded b.2.1 c present).symm
  | console => exact (RawConsole.admitted _ _ a.2.2.1).2.trans (RawConsole.admitted _ _ b.2.2.1).2.symm
  | entropy => exact (RawEntropy.admitted a.2.2.2).trans (RawEntropy.admitted b.2.2.2).symm

private theorem validated {i : Inputs} {f : File} {k : Kernel.Image}
    (a : Kernel.Certified i f k) : valid f k.raw :=
  ⟨a.memory, a.control, a.console, a.entropy⟩

theorem same {i j : Inputs} {f g : File} {k l : Kernel.Image}
    (a : Kernel.Certified i f k) (b : Kernel.Certified j g l) (layout : k.raw = l.raw)
    {p : Nat} (lo : 0x1005a2 ≤ p) (hi : p < k.raw.base) :
    f[p - 0xff000]? = g[p - 0xff000]? := by
  obtain ⟨t, h, low, high⟩ := locate (q := p - 0xff000) (complete k.raw) (by omega) (by omega)
  have v : valid g k.raw := layout.symm ▸ validated b
  rw [← point low high, chunk (validated a) v t h, point low high]

end FormLang.Machine.BootPrimitives
