import FormLang.Stage2.ModuleGuestBudget
import FormLang.Stage2.ModuleGuestMemory

/-! Source-order induction invariant for `row`. The accumulated stream,
name list and declaration list are disjoint, tightly delimited RAM slices.
`RowFrame` records monotone cursors, so composing the frames retains even
unused space inside each buffer. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Stream (raw : Cells) (s : St) : Prop where
  data : At s.mem 1048576 raw
  out : s.regs R.out = 1048576 + raw.length

structure Joined (ds : List Decl) (s : St) : Prop where
  names : At s.mem 2100000 (namesText ds)
  namesPtr : s.regs R.names = 2100000 + (namesText ds).length
  terms : At s.mem 2900000 (lines ds)
  termsPtr : s.regs R.terms = 2900000 + (lines ds).length
  nonempty : ds ≠ [] → namesText ds ≠ [] ∧ lines ds ≠ []

structure Stage (trie : TrieAPI) (src : Source) (xs : List Bound) (s : St) : Prop where
  live : trie.Live (previous xs) s
  count : s.mem 524285 = xs.length
  stream : Stream (sent src xs) s
  joined : Joined (terms xs) s
  cap : Capacity src xs

/-- Addresses outside the control writes and the trie region for the two
declaration passes. In particular `5002` is the saved local cursor. -/
def Apart (a : Nat) := a ≠ 5000 ∧ (a < 5003 ∨ 5005 < a) ∧ a ≠ 524285 ∧
  (a < 3700000 ∨ 8500000 ≤ a)

structure RowFrame (s t : St) : Prop where
  out : s.regs R.out ≤ t.regs R.out
  names : s.regs R.names ≤ t.regs R.names
  terms : s.regs R.terms ≤ t.regs R.terms
  frame : ∀ a, Apart a → (a < s.regs R.out ∨ t.regs R.out ≤ a) →
    (a < s.regs R.names ∨ t.regs R.names ≤ a) →
    (a < s.regs R.terms ∨ t.regs R.terms ≤ a) → t.mem a = s.mem a

/-- A name, line and punctuation have been checked and now have stable
RAM pointers usable by either copy path. -/
structure SourceData (d : Decl) (s : St) : Prop where
  start : 8500000 ≤ s.mem 5003
  link : s.mem 5004 = s.mem 5003 + d.name.length
  name : At s.mem (s.mem 5003) d.name
  first : 8500000 ≤ s.regs R.line
  stop : s.regs R.stop = s.regs R.line + d.line.length
  hi : s.regs R.stop ≤ 9286433
  line : At s.mem (s.regs R.line) d.line
  name_ne : d.name ≠ []
  line_ne : d.line ≠ []

/-- The other cursors and all earlier bytes survive name and rule search. -/
structure Registered (trie : TrieAPI) (prior : List Decl) (d : Decl) (s t : St) : Prop where
  marked : trie.Marked prior d.name (t.regs R.name) t
  node : 3700000 ≤ t.regs R.name ∧ t.regs R.name + 6 ≤ 8500000
  data : SourceData d t
  count : t.mem 524285 = s.mem 524285 + 1
  mode : t.regs R.mode = s.regs R.mode
  line : t.regs R.line = s.regs R.line
  out : t.regs R.out = s.regs R.out
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  frame : ∀ a, Apart a → t.mem a = s.mem a

variable {trie : TrieAPI} {src : Source} {xs : List Bound} {ds prior : List Decl}
  {s t u : St} {raw : Cells} {d : Decl}

theorem RowFrame.trans (a : RowFrame s t) (b : RowFrame t u) : RowFrame s u := by
  refine ⟨Nat.le_trans a.out b.out,Nat.le_trans a.names b.names,Nat.le_trans a.terms b.terms,?_⟩
  intro k ok out names terms
  have := a.out; have := a.names; have := a.terms
  have := b.out; have := b.names; have := b.terms
  exact (b.frame _ ok (by omega) (by omega) (by omega)).trans
    (a.frame _ ok (by omega) (by omega) (by omega))

theorem RowFrame.same (out : t.regs R.out = s.regs R.out) (names : t.regs R.names = s.regs R.names)
    (terms : t.regs R.terms = s.regs R.terms) (mem : ∀ a, Apart a → t.mem a = s.mem a) :
    RowFrame s t := ⟨Nat.le_of_eq out.symm,Nat.le_of_eq names.symm,Nat.le_of_eq terms.symm,
      fun a h _ _ _ => mem a h⟩

theorem Stream.move (stream : Stream raw s) (out : t.regs R.out = s.regs R.out)
    (mem : ∀ i, 1048576 ≤ i → i < s.regs R.out → t.mem i = s.mem i) : Stream raw t :=
  ⟨At_frame stream.data (by rw [←stream.out]; exact mem),out.trans stream.out⟩

theorem Stream.snoc {tail : Cells} (stream : Stream raw s)
    (added : At t.mem (s.regs R.out) tail) (out : t.regs R.out = s.regs R.out + tail.length)
    (mem : ∀ i, 1048576 ≤ i → i < s.regs R.out → t.mem i = s.mem i) : Stream (raw ++ tail) t := by
  rw [stream.out] at added out mem
  exact ⟨At_append.mpr ⟨At_frame stream.data mem,added⟩,by rw [out,List.length_append,Nat.add_assoc]⟩

theorem Joined.move (buf : Joined ds s) (names : t.regs R.names = s.regs R.names)
    (terms : t.regs R.terms = s.regs R.terms)
    (mem : ∀ i, 2100000 ≤ i → i < s.regs R.names ∨ 2900000 ≤ i ∧ i < s.regs R.terms →
      t.mem i = s.mem i) : Joined ds t := by
  rw [buf.namesPtr,buf.termsPtr] at mem
  exact ⟨At_frame buf.names (fun k lo hi => mem k lo (.inl hi)),names.trans buf.namesPtr,
    At_frame buf.terms (fun k lo hi => mem k (by omega) (.inr ⟨lo,hi⟩)),terms.trans buf.termsPtr,
    buf.nonempty⟩

theorem Stage.ranges (a : Stage trie src xs s) :
    (1048576 ≤ s.regs R.out ∧ s.regs R.out ≤ 2097152) ∧
    (2100000 ≤ s.regs R.names ∧ s.regs R.names ≤ 2886432) ∧
    (2900000 ≤ s.regs R.terms ∧ s.regs R.terms ≤ 3686432) := by
  rw [a.stream.out,a.joined.namesPtr,a.joined.termsPtr]
  have := a.cap.out; have := a.cap.names; have := a.cap.terms
  omega

theorem Stage.move (a : Stage trie src xs s) (mem : t.mem = s.mem)
    (heap : t.regs R.heap = s.regs R.heap) (out : t.regs R.out = s.regs R.out)
    (names : t.regs R.names = s.regs R.names) (terms : t.regs R.terms = s.regs R.terms) :
    Stage trie src xs t :=
  ⟨trie.live_frame a.live (.of_eq mem heap),(congrFun mem _).trans a.count,
   a.stream.move out (fun _ _ _ => congrFun mem _),
   a.joined.move names terms (fun _ _ _ => congrFun mem _),a.cap⟩

theorem RowFrame.high (f : RowFrame s t) (done : Stage trie src xs t) {k : Nat}
    (big : 8500000 ≤ k) : t.mem k = s.mem k := by
  have ranges := done.ranges
  exact f.frame _ (by unfold Apart; omega) (by omega) (by omega) (by omega)

theorem RowFrame.low (f : RowFrame s t) (init : Stage trie src xs s) {k : Nat}
    (small : k < 1048576) (away : Apart k) : t.mem k = s.mem k := by
  have ranges := init.ranges
  exact f.frame _ away (by omega) (by omega) (by omega)

theorem Registered.rowFrame (r : Registered trie prior d s t) : RowFrame s t :=
  .same r.out r.names r.terms r.frame

theorem Registered.preserve (r : Registered trie prior d s t) (init : Stage trie src xs s) :
    Stream (sent src xs) t ∧ Joined (ProofSource.terms xs) t := by
  have ranges := init.ranges
  exact ⟨init.stream.move r.out (fun _ _ _ => r.frame _ (by unfold Apart; omega)),
    init.joined.move r.names r.terms (fun _ _ _ => r.frame _ (by unfold Apart; omega))⟩

theorem Registered.move (r : Registered trie prior d s t) (mem : u.mem = t.mem)
    (regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → i ≠ R.kind → i ≠ R.start →
      i ≠ R.target → i ≠ R.split → i ≠ R.proof → u.regs i = t.regs i) :
    Registered trie prior d s u := by
  have eq (i) (h : i ≠ R.p ∧ i ≠ R.ch ∧ i ≠ R.key ∧ i ≠ R.kind ∧ i ≠ R.start ∧
      i ≠ R.target ∧ i ≠ R.split ∧ i ≠ R.proof) : u.regs i = t.regs i := by
    rcases h with ⟨a,b,c,d,e,f,g,h⟩; exact regs i a b c d e f g h
  refine ⟨?_,?_,?_,(congrFun mem _).trans r.count,(eq _ (by decide)).trans r.mode,
    (eq _ (by decide)).trans r.line,(eq _ (by decide)).trans r.out,
    (eq _ (by decide)).trans r.names,(eq _ (by decide)).trans r.terms,
    fun k h => (congrFun mem _).trans (r.frame k h)⟩
  · rw [eq R.name (by decide)]
    exact trie.marked_frame r.marked (.of_eq mem (eq _ (by decide)))
  · rw [eq R.name (by decide)]; exact r.node
  · have dat := r.data
    constructor <;> first | exact dat.name_ne | exact dat.line_ne | skip
    all_goals simp only [mem,eq R.stop (by decide),eq R.line (by decide)]
    all_goals first | exact dat.start | exact dat.link | exact dat.name | exact dat.first |
      exact dat.stop | exact dat.hi | exact dat.line

end FormLang.Stage2.ModuleGuest
