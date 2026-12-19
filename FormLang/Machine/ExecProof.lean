import FormLang.Machine.ExecWindows
import FormLang.Machine.ExecUnits
import FormLang.Machine.ExecGlobals
import FormLang.Machine.RowSite

/-! Soundness of the final-file admission gate for Linux system executables.
The generated-code assertion concerns instructions fetched from installed RX
bytes, not the assembler text. It does not assign semantics to handwritten
machine intervals, nor assume that an invocation of one returns. -/
namespace FormLang.Machine.ExecLink
open Proc ExecSource Observable

structure Certified (src : Sources) (f : File) (k : Image) : Prop where
  elf : ExecFile.accept f = true
  symbols : ExecNames.read f = .ok k.symbols
  parsing : units src = .ok k.modules
  generated : (functions k.modules).isEmpty = false
  helpers : ExecLink.helpers k.symbols k.modules = .ok k.external
  data : ExecData.find (ExecFile.ro f) (ExecFile.space f) (k.modules.map UnitInfo.m)
    k.symbols = .ok k.globals
  addresses : callbacks k.modules k.symbols k.globals = .ok k.links
  plan : locate (ExecFile.code f) k.modules k.symbols (k.globals ++ k.links) k.external = .ok k.plan
  relocation : blocks k.plan.layout k.plan.rows = .ok k.sites
  aligned : RowOrigin.Aligned (functions k.modules) k.external k.plan.layout k.plan.rows
  anchors : machine f k = true
  partition : TextCover.accept (ExecFile.code f) k.sites k.ranges = true
  valid : ∀ s ∈ k.sites, verify (ExecFile.code f) s.pc s.stmt = some s.fall
  edges : Edges.accept k.sites k.raw = true
  frames : SlotFit.accept k.sites = true

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem rejectIf {b : Bool} {e : String} {next : Except String Image} {p : Image}
    (h : (if b then Except.error e else next) = .ok p) : b ≠ true ∧ next = .ok p := by
  split at h
  · contradiction
  exact ⟨by assumption, h⟩

private theorem requireIf {b : Bool} {e : String} {next : Except String Image} {p : Image}
    (h : (if b then next else Except.error e) = .ok p) : b = true ∧ next = .ok p := by
  split at h
  · exact ⟨by assumption, h⟩
  contradiction

variable {src : Sources} {f : File} {k : Image}

theorem certified (ok : check src f = .ok k) : Certified src f k := by
  obtain ⟨elf,h⟩ := requireIf ok
  obtain ⟨syms,hs,h⟩ := bind_ok h
  obtain ⟨us,hu,h⟩ := bind_ok h
  obtain ⟨nonempty,h⟩ := rejectIf h
  obtain ⟨raw,hr,h⟩ := bind_ok h
  obtain ⟨gs,hg,h⟩ := bind_ok h
  obtain ⟨links,hl,h⟩ := bind_ok h
  obtain ⟨plan,hp,h⟩ := bind_ok h
  obtain ⟨ss,hrl,h⟩ := bind_ok h
  obtain ⟨checked,h⟩ := requireIf h
  injection h with e
  subst k
  simp only [translate,Bool.and_eq_true,List.all_eq_true,Site.valid,beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨a,m⟩,t⟩,v⟩,ed⟩,slots⟩ := checked
  exact ⟨elf,hs,hu,by simpa using nonempty,hr,hg,hl,hp,hrl,RowOrigin.sound a,m,t,v,ed,slots⟩

theorem Certified.ordered (h : Certified src f k) :
    RowSite.Ordered (functions k.modules) k.plan.layout k.plan.rows k.sites :=
  RowSite.ordered h.aligned h.relocation

theorem Certified.loaded (h : Certified src f k) (before : Nat → Nat) :
    ∀ s ∈ k.sites, verify (ExecFile.view f (ExecFile.load f before)) s.pc s.stmt = some s.fall := by
  rw [ExecFile.loaded h.elf before]
  exact h.valid

/-- Every executable byte comes from an explicitly located assembly interval
or a translated source statement.  In the second case give the actual parse,
relocation and semantic result for arbitrary input machine states. -/
theorem covered (ok : check src f = .ok k) {p : Nat}
    (lo : (ExecFile.code f).start ≤ p) (hi : p < (ExecFile.code f).limit) :
    (∃ s ∈ k.sites, s.pc ≤ p ∧ p < s.fall ∧
      (∃ b ∈ k.plan.rows, Linked k.plan.layout b s ∧
        ∃ d, (s.owner,b.line) ∈ RowOrigin.rows d ∧
          ∃ m ∈ k.modules, d ∈ m.m.functions ∧ ∃ x ∈ src, ExecUnits.Origin x m) ∧
      (∀ before t, Option.Rel Agrees
        (run (ExecFile.view f (ExecFile.load f before)) s.cost s.pc t)
        (s.stmt.eval s.fall t.f t.r)) ∧
      (∀ before t v, run (ExecFile.view f (ExecFile.load f before)) s.cost s.pc t = some v →
        Edges.Post k.sites k.raw s v.1)) ∨
    ∃ g, ExecWindows.Window f k p g ∧ ∃ name, (g.index,name) ∈ insertions k.modules := by
  have h := certified ok
  rcases ExecWindows.covered h.anchors h.partition lo hi with ⟨s,m,a,b⟩ | raw
  · obtain ⟨r,rw,link⟩ := Relocate.blocks_mem h.relocation m
    have elem : (s.owner,r.line) ∈ (functions k.modules).flatMap RowOrigin.rows := by
      rw [← h.aligned.order,show s.owner = r.owner from congrArg Prod.fst link.1]
      exact List.mem_map.mpr ⟨r,rw,rfl⟩
    obtain ⟨d,mem,row⟩ := List.mem_flatMap.mp elem
    refine .inl ⟨s,m,a,b,⟨r,rw,link,d,row,ExecUnits.source h.parsing mem⟩,
      fun before t => Proc.refine (h.loaded before s m) t,?_⟩
    intro before t v steps
    obtain ⟨o,e,eq⟩ := backward (h.loaded before s m) steps
    rw [eq.1]
    exact Edges.closed h.edges m e
  · exact .inr raw

/-- Two directions at exact instruction cost, plus a characterization of
every failed generated-code run. Ready requires only the right locations
and visible inputs: it does not assume a successful source execution. -/
theorem execution (ok : check src f = .ok k) (before : Nat → Nat)
    {u : Nat × CPU} {x : Out} (a : Agrees u x) (path : List Site) :
    let code := ExecFile.view f (ExecFile.load f before)
    (∀ y, Runs k.sites x path y → ∃ v, run code (cost path) u.1 u.2 = some v ∧ Agrees v y) ∧
    (Ready k.sites x path → ∀ v, run code (cost path) u.1 u.2 = some v →
      ∃ y, Runs k.sites x path y ∧ Agrees v y) ∧
    (Ready k.sites x path → run code (cost path) u.1 u.2 = none →
      ∃ pre s tail y v, path = pre ++ s :: tail ∧ Runs k.sites x pre y ∧
        run code (cost pre) u.1 u.2 = some v ∧ Agrees v y ∧
        (∀ n ≤ cost pre, run code n u.1 u.2 ≠ none) ∧ s ∈ k.sites ∧ y.pc = s.pc ∧
        Visible s y ∧ OnlyFault.DE s.stmt y.frame ∧ run code s.cost v.1 v.2 = none) := by
  have v := (certified ok).loaded before
  exact ⟨fun _ => Verified.simulate v a,fun r _ => Verified.reflect_run v a r,
    OnlyFault.generated_fault v a⟩

end FormLang.Machine.ExecLink
