import FormLang.Stage2.ModuleGuestStage
import FormLang.Stage2.ModuleGuestCopy

/-! Two disjoint advancing buffers, one for reporting names and one for
term text. Keeping their *separate* frames matters because the buffers
are separated by unused RAM and have different lengths. -/
namespace FormLang.Stage2.ModuleGuest.Term
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Added (s t : St) (ns text : Cells) : Prop where
  names : At t.mem (s.regs R.names) ns
  terms : At t.mem (s.regs R.terms) text
  n : t.regs R.names = s.regs R.names + ns.length
  m : t.regs R.terms = s.regs R.terms + text.length
  regs : ∀ i, i ≠ R.names → i ≠ R.terms → i ≠ R.p → t.regs i = s.regs i
  frame : ∀ i, (i < s.regs R.names ∨ t.regs R.names ≤ i) →
    (i < s.regs R.terms ∨ t.regs R.terms ≤ i) → t.mem i = s.mem i

variable {s t u : St} {ns text ns' text' : Cells} {ds : List Decl} {d : Decl}

namespace Added

theorem refl (s : St) : Added s s [] [] :=
  ⟨At_nil _ _,At_nil _ _,rfl,rfl,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem setP (a : Added s t ns text) (p : Nat) : Added s (setReg t R.p p) ns text := by
  refine ⟨a.names,a.terms,a.n,a.m,?_,a.frame⟩
  intro i h k z
  simp [setReg,z,a.regs i h k z]

theorem append (a : Added s t ns text) (b : Added t u ns' text')
    (disjoint : u.regs R.names ≤ s.regs R.terms) : Added s u (ns ++ ns') (text ++ text') := by
  have n := a.n; have m := a.m; have n' := b.n; have m' := b.m
  refine ⟨At_append.mpr ⟨At_frame a.names ?_,n ▸ b.names⟩,
    At_append.mpr ⟨At_frame a.terms ?_,m ▸ b.terms⟩,?_,?_,?_,?_⟩
  · exact fun _ _ _ => b.frame _ (by omega) (by omega)
  · exact fun _ _ _ => b.frame _ (by omega) (by omega)
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · exact fun i h k z => (b.regs i h k z).trans (a.regs i h k z)
  · exact fun _ _ _ => (b.frame _ (by omega) (by omega)).trans (a.frame _ (by omega) (by omega))

theorem of_name (h : Copy.Done .name ns s t) : Added s t ns [] := by
  have terms : t.regs R.terms = s.regs R.terms := h.regs _ (by decide) (by decide)
  refine ⟨h.wrote.data,At_nil _ _,h.dest,terms,fun i hn _ hp => h.regs i hp hn,?_⟩
  intro i hn _
  rw [show t.regs R.names = s.regs R.names + ns.length from h.dest] at hn
  exact h.wrote.frame _ hn

theorem of_text (h : Copy.Done .text text s t) : Added s t [] text := by
  have names : t.regs R.names = s.regs R.names := h.regs _ (by decide) (by decide)
  refine ⟨At_nil _ _,h.wrote.data,names,h.dest,fun i _ ht hp => h.regs i hp ht,?_⟩
  intro i _ ht
  rw [show t.regs R.terms = s.regs R.terms + text.length from h.dest] at ht
  exact h.wrote.frame _ ht

theorem row (a : Added s t ns text) : RowFrame s t :=
  ⟨Nat.le_of_eq (a.regs R.out (by decide) (by decide) (by decide)).symm,
    by rw [a.n]; omega,by rw [a.m]; omega,fun i _ _ => a.frame i⟩

theorem table (a : Added s t ns text) (lo : 5000 < s.regs R.names)
    (sep : t.regs R.names ≤ s.regs R.terms) (hi : t.regs R.terms ≤ 3700000) : TableFrame s t := by
  have n := a.n; have m := a.m
  exact ⟨a.regs _ (by decide) (by decide) (by decide),a.frame _ (by omega) (by omega),
    fun _ _ _ => a.frame _ (by omega) (by omega),fun _ _ _ => a.frame _ (by omega) (by omega)⟩

theorem data (a : Added s t ns text) (orig : SourceData d s) (lo : 5004 < s.regs R.names)
    (sep : t.regs R.names ≤ s.regs R.terms) (hi : t.regs R.terms ≤ 3700000) : SourceData d t := by
  have n := a.n; have m := a.m
  have name := orig.start; have line := orig.first
  have low (k : Nat) (h : k ≤ 5004) : t.mem k = s.mem k := a.frame k (by omega) (by omega)
  have addr : t.regs R.line = s.regs R.line := a.regs _ (by decide) (by decide) (by decide)
  have stop : t.regs R.stop = s.regs R.stop := a.regs _ (by decide) (by decide) (by decide)
  have air (k : Nat) (h : 8500000 ≤ k) : t.mem k = s.mem k := a.frame k (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,orig.name_ne,orig.line_ne⟩
  · rw [low _ (by decide)]; exact name
  · rw [low 5004 (by decide),low 5003 (by decide)]; exact orig.link
  · rw [low _ (by decide)]
    exact At_frame orig.name fun k l _ => air k (by omega)
  · rw [addr]; exact line
  · rw [stop,addr]; exact orig.stop
  · rw [stop]; exact orig.hi
  · rw [addr]; exact At_frame orig.line fun k l _ => air k (by omega)

theorem cursors (a : Added s t (extra ds d.name) (extra ds d.line)) (buf : Joined ds s) :
    t.regs R.names = 2100000 + (namesText (ds ++ [d])).length ∧
    t.regs R.terms = 2900000 + (lines (ds ++ [d])).length := by
  rw [names_snoc,lines_snoc,List.length_append,List.length_append,a.n,a.m,
    buf.namesPtr,buf.termsPtr,Nat.add_assoc,Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem joined (a : Added s t (extra ds d.name) (extra ds d.line)) (buf : Joined ds s)
    (ne : d.name ≠ []) (ne' : d.line ≠ []) (room : t.regs R.names ≤ 2900000) :
    Joined (ds ++ [d]) t := by
  obtain ⟨n,m⟩ := a.cursors buf
  have ns := buf.namesPtr; have ts := buf.termsPtr
  have an := a.n
  refine ⟨?_,n,?_,m,?_⟩
  · rw [names_snoc,At_append,←ns]
    exact ⟨At_frame buf.names (fun i lo hi => a.frame i (by omega) (by omega)),a.names⟩
  · rw [lines_snoc,At_append,←ts]
    exact ⟨At_frame buf.terms (fun i lo hi => a.frame i (by omega) (by omega)),a.terms⟩
  · intro _
    rw [names_snoc,lines_snoc]
    by_cases empty : ds = [] <;> simp [extra,empty,ne,ne']

end Added
end FormLang.Stage2.ModuleGuest.Term
