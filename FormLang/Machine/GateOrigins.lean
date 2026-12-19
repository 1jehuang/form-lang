import FormLang.Machine.KernelLink
import FormLang.Machine.Primitives

namespace FormLang.Machine.GateOrigins
open Proc Observable Primitives

inductive Route where
  | site (s : Site)
  | port (o : Primitives.Op)
  | startReturn
  | trapReturn

/-- The two return addresses are the words pushed in BootLong. -/
def Route.pc (r : Raw) : Route → Nat
  | .site s => s.pc
  | .port o => o.pc r
  | .startReturn => 0x10020b
  | .trapReturn => 0x1004bd

def Valid (k : Kernel.Image) : Route → Prop
  | .site s => s ∈ k.sites
  | .port o => o.present k.raw
  | .startReturn | .trapReturn => True

variable {i : Inputs} {f : File} {k : Kernel.Image} {s : Site} {x y : Out}

theorem direct (h : Kernel.Certified i f k) (m : s ∈ k.sites) (step : Step s x y)
    (d : ∀ v, s.stmt ≠ .leave v) : ∃ a, Valid k a ∧ Route.pc k.raw a = y.pc := by
  rcases Progress.available h.edges m step d with ⟨n,p,_⟩ | ⟨t,mt,e,_⟩
  · obtain ⟨o,mo,e,_⟩ := (mem_ports_iff _ _ n).mp p
    exact ⟨.port o,mo,e⟩
  · exact ⟨.site t,mt,e.symm⟩

theorem continuation (h : Kernel.Certified i f k) (m : s ∈ k.sites) (step : Step s x y)
    {q vs} (call : s.stmt = .call q vs) :
    ∃ t, Valid k (.site t) ∧ t.owner = s.owner ∧ Route.pc k.raw (.site t) = s.fall := by
  have ev := step.2.2
  unfold Observable.eval at ev
  have post := Edges.closed h.edges m ev
  simp only [Edges.Post,call] at post
  obtain ⟨t,mt,owner,e,_⟩ := post.2.2.2
  exact ⟨t,mt,owner,e⟩

private theorem portLower {r : Raw} {o : Primitives.Op} (m : o.present r) : 0x1004bd < o.pc r := by
  suffices ∀ a ∈ ops r, 0x1004bd < a.pc r from this o m
  obtain ⟨c⟩ := r
  cases c <;> decide

private theorem siteLower (h : Kernel.Certified i f k) (m : s ∈ k.sites) : 0x1004bd < s.pc := by
  have lo : 0x1004bd < k.raw.base := by
    unfold Raw.base
    split <;> decide
  exact Nat.lt_of_lt_of_le lo (range_of_chain h.translated m).1

theorem unique (h : Kernel.Certified i f k) {a b : Route} (ma : Valid k a) (mb : Valid k b)
    (e : Route.pc k.raw a = Route.pc k.raw b) : a = b := by
  cases a <;> cases b <;> simp only [Valid,Route.pc] at ma mb e
  case site.site => exact congrArg Route.site (h.same mb ma e)
  case port.port => exact congrArg Route.port (Op.unique ma mb e)
  case site.port => exact (Nat.ne_of_lt (h.no_overlap ma _ mb) e.symm).elim
  case port.site => exact (Nat.ne_of_lt (h.no_overlap mb _ ma) e).elim
  all_goals try rfl
  all_goals first | have l := siteLower h ma | have l := siteLower h mb | have l := portLower ma | have l := portLower mb | skip
  all_goals omega

end FormLang.Machine.GateOrigins
