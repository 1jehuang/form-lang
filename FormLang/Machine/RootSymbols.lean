import FormLang.Machine.Admission

namespace FormLang.Machine.RootSymbols
open Proc

variable {i : Inputs} {f g : File} {k l : Kernel.Image}

private theorem profile (a b : Raw) (h : a.entries.length = b.entries.length) : a = b := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> first | rfl | contradiction

theorem raw (u : Kernel.Admitted i f k) (v : Kernel.Admitted i g l) : k.raw = l.raw := by
  have h := (SourceOrder.prepareLink_ok u.sources).2.1.symm.trans
    (SourceOrder.prepareLink_ok v.sources).2.1
  apply profile
  simpa using congrArg List.length h

open RowOrigin in
private theorem offsets (ds : List Definition) {xs ys : List Pending}
    (h : xs.map Pending.pc = ys.map Pending.pc) : entries ds xs = entries ds ys := by
  induction ds generalizing xs ys with
  | nil => rfl
  | cons d ds ih =>
    have a : address xs 0 = address ys 0 := by
      cases xs <;> cases ys <;> simp [address] at h ⊢ <;> exact h.1
    rw [entries, entries, a, ih (xs := xs.drop (rows d).length) (ys := ys.drop (rows d).length)]
    rw [List.map_drop, List.map_drop, h]

theorem roots (u : Kernel.Admitted i f k) (v : Kernel.Admitted i g l)
    (pc : k.program.rows.map Pending.pc = l.program.rows.map Pending.pc) :
    k.start = l.start ∧ k.trap = l.trap := by
  obtain ⟨ms, p, a, _⟩ := KernelOrder.sound u.toCertified u.order
  obtain ⟨ns, q, b, _⟩ := KernelOrder.sound v.toCertified v.order
  rw [p] at q
  cases q
  have names : k.program.layout.names = l.program.layout.names := by
    rw [a.names, b.names, offsets _ pc, raw u v]
  have same (n : String) : k.program.layout.function n 1 = l.program.layout.function n 1 := by
    unfold Layout.function
    rw [names]
  exact ⟨Except.ok.inj (u.startPC.symm.trans ((same _).trans v.startPC)),
    Except.ok.inj (u.trapPC.symm.trans ((same _).trans v.trapPC))⟩

end FormLang.Machine.RootSymbols
