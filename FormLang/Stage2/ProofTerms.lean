import FormLang.Stage2.ProofNames
import FormLang.Stage2.TermSourceNames
import FormLang.Stage2.TermQuote
import FormLang.Stage2.TermConsistency

/-! Exactly one ordered dependent kernel invocation, with the original job
bytes, the three counted spans, and an untrusted copy of the action frame.
A parser's own declaration count and a saved kernel verdict are not inputs. -/
namespace FormLang.Stage2.ProofTerms
open TermKernel TermSource TermQuote
open ProofSource (Plan Planned)

abbrev Lines := List ProofSource.Decl

def mode (large : Bool) := if large then Mode.hosted else Mode.small

def text (ds : Lines) := [10].intercalate (ds.map ProofSource.Decl.line)

def check (large : Bool) (snap : Snapshot) (ds : Lines) (raw : Option Bytes) : Bool :=
  if ds.isEmpty then raw.isNone else
  match parse (mode large) (expand snap) (text ds), raw with
  | some f, some words =>
    f.words == words && (verifyWith (mode large) words).isOk
  | _, _ => false

structure Run (large : Bool) (snap : Snapshot) (ds : Lines) (raw : Option Bytes)
    (f : Frame) (table : List Decl) : Prop where
  present : ds ≠ []
  frame : raw = some f.words
  source : Parsed (mode large) (expand snap) (text ds) f
  verified : verifyWith (mode large) f.words = .ok table

variable {large : Bool} {snap : Snapshot} {ds : Lines} {raw : Option Bytes}
  {f : Frame} {table : List Decl}

theorem check_iff : check large snap ds raw = true ↔
    (ds = [] ∧ raw = none) ∨ ∃ f table, Run large snap ds raw f table := by
  constructor
  · unfold check
    split
    · rename_i h
      simp [List.isEmpty_iff.mp h]
      exact Or.inl
    · rename_i h
      intro ok
      cases parsed : parse (mode large) (expand snap) (text ds) with
      | none => rw [parsed] at ok; contradiction
      | some frame =>
        cases raw with
        | none => rw [parsed] at ok; contradiction
        | some words =>
          rw [parsed] at ok
          obtain ⟨same,verify⟩ := Bool.and_eq_true_iff.mp ok
          have sameWords : frame.words = words := beq_iff_eq.mp same
          subst words
          cases e : verifyWith (mode large) frame.words with
          | error _ => rw [e] at verify; contradiction
          | ok tab => exact .inr ⟨frame,tab,by simpa using h,rfl,parse_sound parsed,e⟩
  · rintro (⟨rfl,rfl⟩ | ⟨f,tab,h⟩)
    · rfl
    · simp [check,h.present,h.frame,parse_iff.mpr h.source,h.verified,Except.isOk]; rfl

theorem quoteOK (s : Snapshot) : ExpansionOK (expand s) :=
  ⟨expand_aligned,commits_expand⟩

theorem Run.ordered (r : Run large snap ds raw f table) :
    Checked table ∧ table.length = f.declared ∧ table.map Decl.kind = f.kinds ∧
    commits f.words.tail = f.kinds := by
  obtain ⟨valid,count,order⟩ := r.source.checked (quoteOK snap) r.verified
  exact ⟨valid,count,order,r.source.commits (quoteOK snap)⟩

theorem Run.consistent (r : Run large snap ds raw f table) :
    ∀ d ∈ table, ¬ Conv d.target (.pi (.sort 0) (.var 1)) :=
  fun _ h => verifyWith_consistent r.verified h

variable {imp root : Bytes} {p : Plan}

abbrev lines (p : Plan) := ProofSource.terms p.assigned

theorem Run.names (r : Run large snap (lines p) raw f table) (ok : Planned large imp root p) :
    f.names = (lines p).map ProofSource.Decl.name ∧ table.length = (lines p).length := by
  have eq := r.source.reported r.present ok.term_lines.1 ok.term_lines.2
  refine ⟨eq,r.ordered.2.1.trans ?_⟩
  simpa only [Frame.names,Frame.declared,List.length_map] using congrArg List.length eq

/-- A row is selected by its actual position in the original term subsequence,
not by choosing some successful declaration from the output table. -/
theorem Run.row (r : Run large snap (lines p) raw f table) (ok : Planned large imp root p)
    {i : Nat} {d : ProofSource.Decl} (pos : (lines p)[i]? = some d) :
    ∃ a entry, f.rows[i]? = some a ∧ table[i]? = some entry ∧
      Line d.line a ∧ a.name = d.name ∧ a.kind = entry.kind ∧ Certified entry ∧
      ¬ Conv entry.target (.pi (.sort 0) (.var 1)) ∧
      (a.kind = .thm → Typing [] entry.target (.sort 0) ∧ Typing [] entry.witness entry.target) := by
  obtain ⟨names,len⟩ := r.names ok
  have indexed := congrArg (·[i]?) names
  simp only [Frame.names,List.getElem?_map,pos,Option.map_some] at indexed
  obtain ⟨a,hit,spelling⟩ := Option.map_eq_some_iff.mp indexed
  have inside : i < table.length := len.symm ▸ (List.getElem?_eq_some_iff.mp pos).choose
  let entry := table[i]
  have slot : table[i]? = some entry := List.getElem?_eq_getElem inside
  have member := List.mem_iff_getElem?.mpr ⟨i,slot⟩
  have kind := congrArg (·[i]?) r.ordered.2.2.1
  simp only [Frame.kinds,List.getElem?_map,hit,slot,Option.map_some,Option.some.injEq] at kind
  obtain ⟨line,_,_,_,source,read,_⟩ := r.source.slot hit
  have clean : ∀ l ∈ (lines p).map ProofSource.Decl.line, 10 ∉ l := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact ok.term_lines.1 x hx
  rw [text,List.splitOn_intercalate 10 clean (by simpa using r.present),
    List.getElem?_map,pos] at source
  cases source
  refine ⟨a,entry,hit,slot,read,spelling,kind.symm,r.ordered.1.mem member,
    r.consistent _ member,?_⟩
  intro thm
  obtain ⟨q,hq,target,witness⟩ := r.source.theorem_typing (quoteOK snap) r.verified hit thm
  cases Option.some.inj (slot.symm.trans hq)
  exact ⟨target,witness⟩

end FormLang.Stage2.ProofTerms
