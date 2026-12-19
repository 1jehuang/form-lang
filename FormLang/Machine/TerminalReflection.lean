import FormLang.Machine.Running

namespace FormLang.Machine.TerminalReflection
open Proc Session Spine CutPulse EndToEnd SourceClock Supervisor

variable {f : File} {k : Kernel.Image} {w : World} {n j : Nat}
  {t : BareCPU.Registers} {exit : Supervisor.End} {m : RAM}

inductive Terminal : Supervisor.End → Prop where
  | halt : Terminal .halt
  | waitIRQ : Terminal .waitIRQ
  | divide (ip : Nat) : Terminal (.divide ip)

/-- Only the event list is cleared, even with arbitrary future inputs. -/
theorem sticky (e : BareCPU.execute f w j = some t)
    (out : t.out.next = .outside exit m) (stop : Terminal exit) (r : Nat) :
    BareCPU.execute f w (j + (r+1)) = some (quiet t) := by
  have one (a : Nat) (u : BareCPU.Registers) (h : u.out.next = .outside exit m) :
      BareCPU.step f (w.input a) u = some (quiet u) := by
    cases stop <;> simp [BareCPU.step,h]
  induction r with
  | zero => rw [BareCPU.extend e, BareCPU.run, one j t out, Option.bind_some, BareCPU.run]
  | succ r ih =>
    rw [← Nat.add_assoc, BareCPU.extend ih, BareCPU.run, one _ (quiet t) out,
      Option.bind_some, BareCPU.run]
    rfl

def Matches (f : File) (k : Kernel.Image) (m : RAM) (src dst : Supervisor.End) : Prop :=
  dst = src ∨ ∃ d ∈ k.sites, ∃ ip q, src = .divide d.pc ∧ dst = .divide ip ∧
    d.pc ≤ ip ∧ ip < d.fall ∧ (PhysicalFetch.view f m).fetch ip = some (.plain .div,q)

/-- A terminal observation need not itself coincide with a source boundary. -/
theorem reflect (cut : Running.Cut f k w n) (le : j ≤ time f k w n)
    (e : BareCPU.execute f w j = some t) (out : t.out.next = .outside exit m)
    (stop : Terminal exit) :
    let s := spec f k (sampled f k w) n
    (∃ src, s.out.next = .outside src m ∧ Terminal src ∧ Matches f k m src exit) ∧
    s.out.bank = t.out.bank ∧
    ∀ r, BareCPU.execute f w (j + (r+1)) = some (quiet t) := by
  intro s
  obtain ⟨u,run,rep,_⟩ := cut
  have stable : u.out.next = .outside exit m ∧ u.out.bank = t.out.bank := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
    rw [hr] at run
    cases r with
    | zero => cases Option.some.inj (run.symm.trans e); exact ⟨out,rfl⟩
    | succ r => cases Option.some.inj (run.symm.trans (sticky e out stop r)); exact ⟨out,rfl⟩
  change Clocked.Reports f k (readSpec s) (readCPU u) at rep
  obtain ⟨ram,bank,_,point⟩ := rep
  cases h : s.out.next with
  | inside x => simp [readSpec,readCPU,observe,h,stable.1] at point
  | outside src mem =>
    simp [readSpec,readCPU,observe,h,stable.1] at ram bank point
    subst mem
    refine ⟨⟨src,rfl,?_,by simpa [Matches] using point⟩,bank.symm.trans stable.2,sticky e out stop⟩
    rcases point with eq | ⟨d,_,eq,_⟩
    · exact eq ▸ stop
    · rw [eq]; constructor

end FormLang.Machine.TerminalReflection
