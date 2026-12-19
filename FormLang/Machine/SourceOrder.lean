import FormLang.Machine.Resolve
import FormLang.Machine.KernelSource

namespace FormLang.Machine.SourceOrder
open Proc

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem parsed {xs : List (String × List String)} {ms : List Module}
    {g : String × List String → Except String Module}
    (hg : ∀ x m, g x = .ok m → readModule x.2 (x.1 == "Entry") = .ok m)
    (h : xs.mapM g = .ok ms) :
    xs.mapM (fun x => readModule x.2 (x.1 == "Entry")) = .ok ms := by
  induction xs generalizing ms with
  | nil => exact h
  | cons x xs ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨m, hm, h⟩ := bind_ok h
    obtain ⟨tail, ht, h⟩ := bind_ok h
    rw [hg x m hm, ih ht]
    exact h

private theorem rejectIf {b : Bool} {e : String} {next : Except String Program} {p : Program}
    (h : (if b then Except.error e else next) = .ok p) : b ≠ true ∧ next = .ok p := by
  split at h
  · contradiction
  exact ⟨by assumption, h⟩

private theorem requireIf {b : Bool} {e : String} {next : Except String Program} {p : Program}
    (h : (if b then next else Except.error e) = .ok p) : b = true ∧ next = .ok p := by
  split at h
  · exact ⟨by assumption, h⟩
  contradiction

/-- Preparation binds the ABI and the ordinary profile to the same parse used for packing. -/
theorem prepareLink_ok {inputs : Inputs} {f : File} {prog : Program}
    (h : prepareLink inputs f = .ok prog) :
    inputs.uniqueNames = true ∧
    inputs.trusted = prog.raw.entries.map (fun (n,a,_) => (n,a)) ∧
    ∃ modules, inputs.sources.mapM (fun x => readModule x.2 (x.1 == "Entry")) = .ok modules ∧
      inputs.ordinary = (modules.flatMap Module.functions).map (fun d => (d.name,d.arity)) ∧
      Proc.pack f modules = .ok prog.layout.globals := by
  obtain ⟨hu, h⟩ := rejectIf h
  obtain ⟨ht, h⟩ := requireIf h
  obtain ⟨ms, hm, h⟩ := bind_ok h
  obtain ⟨ho, h⟩ := rejectIf h
  obtain ⟨gs, hg, h⟩ := bind_ok h
  obtain ⟨s, _, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := rejectIf h
  injection h with he
  subst prog
  refine ⟨by simpa using hu, (beq_iff_eq.mp ht).symm, ms, parsed ?_ hm, ?_, hg⟩
  · rintro ⟨n,src⟩ m
    dsimp only
    cases readModule src (n == "Entry") with
    | error => intro h; contradiction
    | ok => exact fun h => h
  · symm
    simpa using ho

end FormLang.Machine.SourceOrder
