import FormLang.Machine.Running

namespace FormLang.Machine.TickCoverage
open Proc Session Spine CutPulse EndToEnd SourceClock NativeLayout

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World} {j : Nat}

def At (f : File) (t : BareCPU.Registers) : Prop :=
  match t.out.next with
  | .outside _ _ => True
  | .inside (p,c) =>
    ((raw f).base ≤ p ∧ ∃ op q, (PhysicalFetch.view f c.f.mem).fetch p = some (op,q)) ∨
    (p < (raw f).base ∧ EntryIntegrity.pristine f c.f.mem (raw f).base ∧
      (p = 0x10020b ∨ p = 0x1004bd ∨ ∃ o, helper (raw f) p = some o))

theorem at_tick (now : Running.Tick f k w j) (next : Running.Tick f k w (j+1)) :
    ∃ t, BareCPU.execute f w j = some t ∧ At f t := by
  obtain ⟨t,e,_⟩ := now
  obtain ⟨u,h,_⟩ := next
  refine ⟨t,e,?_⟩
  rw [BareCPU.extend e, BareCPU.run] at h
  obtain ⟨_,hs,_⟩ := Option.bind_eq_some_iff.mp h
  unfold At
  cases hn : t.out.next with
  | outside => trivial
  | inside pc =>
    obtain ⟨p,c⟩ := pc
    simp only [BareCPU.step, hn, Option.map_eq_some_iff] at hs
    obtain ⟨_,hc,_⟩ := hs
    by_cases le : (raw f).base ≤ p
    · refine Or.inl ⟨le,?_⟩
      cases hf : (PhysicalFetch.view f c.f.mem).fetch p with
      | some pair => exact ⟨pair.1,pair.2,rfl⟩
      | none => simp [BareCPU.call, le, BareCPU.ordinary, PhysicalFetch.step, Proc.tick, hf] at hc
    · refine Or.inr ⟨Nat.lt_of_not_ge le,?_⟩
      by_cases clean : EntryIntegrity.pristine f c.f.mem (raw f).base
      · refine ⟨clean,?_⟩
        by_cases a : p = 0x10020b
        · exact .inl a
        by_cases b : p = 0x1004bd
        · exact .inr (.inl b)
        cases hh : helper (raw f) p with
        | some o => exact .inr (.inr ⟨o,rfl⟩)
        | none => simp [BareCPU.call, le, clean, a, b, hh] at hc
      · simp [BareCPU.call, le, clean] at hc

theorem checked (file : Kernel.admit i f = .ok k) (w : World) (n : Nat)
    (lt : j < time f k w (Preflight.first f k (sampled f k w) n).index) :
    ∃ t, BareCPU.execute f w j = some t ∧ At f t := by
  have ticks := (Running.checked file w n).2.2
  exact at_tick (ticks j (Nat.le_of_lt lt)) (ticks (j+1) lt)

theorem forever (run : Running.Faithful f k w) (j : Nat) :
    ∃ t, BareCPU.execute f w j = some t ∧ At f t :=
  at_tick (run.every j) (run.every (j+1))

end FormLang.Machine.TickCoverage
