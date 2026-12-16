import FormLang.Stage2.TermHeapTrace

/-!
# From a returning physical frame to the executable and declarative kernel

`Accept` begins before the `cold` clear on arbitrary RAM and ends after
both `finish` stores. The conclusion of `Accept.sound` includes the hosted
`check`, even for a small frame. The converse need not hold: the kernel
can accept despite insufficient physical resources or duplicate pointers.

Scope: a successful trace of the named blocks, using `Nat` arithmetic,
`Fits` on tail scalars and the bounded arbitrary lift at `with_result_type`.
This does not connect a compiled binary to those blocks or assert that a
hardware subtraction implements the saturating word-5 decrement.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermKernel

def profile (m : Mem) : Mode := if m 524284 = 524288 then .hosted else .small

def endPC (m : Mem) := m 524288 + m 524288 + 524288 + 1

def words (m : Mem) := m 524288 :: pairs m 524289 (m 524288)

/-- Neither a decoded word list, a global row, nor a comparison answer is
an input. The guest's three finish guards are on the actual registers. -/
inductive Accept (m : Mem) : World → Nat → Prop where
  | success {u : World} {r : Regs} {left} : m 524288 ≤ (profile m).limit →
      Trace (endPC m) 524289 (boot m) ⟨0,50000,100000,100000⟩ (profile m).depth u r left →
      r.globals ≠ 0 → r.ctx = 50000 → r.sp = 100000 →
      Accept m (put2 u 524286 r.globals 1) left

structure Verified (m : Mem) (u : World) (left : Nat) (ds : List Decl) : Prop where
  exactMode : verifyWith (profile m) (words m) = .ok ds
  hosted : verify (words m) = .ok ds
  count : u.mem 524286 = ds.length
  flag : u.mem 524287 = 1
  checked : Checked ds
  kinds : ds.map Decl.kind = commits (words m).tail
  budget : left ≤ (profile m).depth
  layout : Layout u ⟨ds,[],[]⟩ ((profile m).depth-left)
  intact : ∀ a, 524288 ≤ a → a < 1600000 → u.mem a = m a

variable {m : Mem} {u : World} {ds : List Decl} {left i a d : Nat}

theorem endPC_bound (cap : m 524288 ≤ (profile m).limit) : endPC m ≤ 1600000 := by
  have lim : (profile m).limit ≤ 524288 := by cases profile m <;> decide
  unfold endPC; omega

theorem boot_input (m : Mem) : InputSame ⟨0,m⟩ (boot m) := by
  intro a lo hi
  simp only [boot,cold_frame _ (by omega : a < 2500100 ∨ 2598404 ≤ a),Isa.upd]; grind

private theorem finish_shape {σ : State} (ctx : context σ.binders = 50000)
    (sp : σ.sp = 100000) : σ = ⟨σ.globals,[],[]⟩ := by
  obtain ⟨ds,bs,es⟩ := σ
  have nil : bs = [] := List.length_eq_zero_iff.mp (by simp only [context] at ctx; omega)
  subst bs
  change 100000+2*es.length = 100000 at sp
  have empty : es = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty]

private theorem finish_layout (h : Layout u ⟨ds,[],[]⟩ d) :
    Layout (put2 u 524286 ds.length 1) ⟨ds,[],[]⟩ d ∧
    InputSame u (put2 u 524286 ds.length 1) := by
  have w := put2_writes (p := 524286) h.ready (.inr (by decide)) (.inr (by decide)) ds.length 1
  have cap : ds.length ≤ 16384 := h.globalCap
  refine ⟨⟨w.ready,cap,h.depth,h.space,h.globals.old w.toOld ?_,trivial,trivial⟩,w.input (by decide)⟩
  change Between _ _ 10000 (TermCompact.root (ds.length+ds.length))
  intro a lo hi; unfold TermCompact.root at hi
  exact w.frame _ (.inl (by omega)) (.inl (by omega))

/-- The checker depth, frame size, initial state and typed output are all
forced by the selected profile and the successful *word* trace. -/
theorem Accept.sound (path : Accept m u left) : ∃ ds, Verified m u left ds := by
  cases path with
  | @success t r left cap trace nonempty ctx sp =>
    have bound := endPC_bound cap
    obtain ⟨n,τ,last,run,eq,le,layout,window⟩ := trace.refines (Layout.boot m) rfl
      (by decide : 524288 ≤ 524289) bound
    subst r
    have count : n = m 524288 := by unfold endPC at last; omega
    subst n
    obtain ⟨ds,closed⟩ : ∃ ds, τ = ⟨ds,[],[]⟩ := ⟨_,finish_shape ctx sp⟩
    subst τ
    have pos : 0 < ds.length := Nat.pos_of_ne_zero nonempty
    rw [Nat.zero_add,(boot_input m).pairs (by decide : 524288 ≤ 524289)
      (by unfold endPC at bound; omega)] at run
    have verified : verifyWith (profile m) (words m) = .ok ds :=
      verifyWith_ok_iff.mpr ⟨cap,pairs_length ..,run,pos⟩
    have hosted : verify (words m) = .ok ds := by
      cases e : profile m with
      | small => rw [e] at verified; exact hosted_of_small verified
      | hosted => rw [e] at verified; exact verified
    obtain ⟨_,checked,kinds⟩ := verifyWith_sound verified
    rw [Nat.zero_add] at layout
    obtain ⟨done,keep⟩ := finish_layout layout
    exact ⟨ds,verified,hosted,rfl,rfl,checked,kinds,le,done,
      (boot_input m).trans (window.trans keep)⟩

theorem Verified.verdict (v : Verified m u left ds) :
    TermKernel.verdict (profile m) (words m) = (u.mem 524286,u.mem 524287) := by
  rw [TermKernel.verdict,v.exactMode,v.count,v.flag]

theorem Accept.check (path : Accept m u left) : TermKernel.check (words m) (u.mem 524286) = true := by
  obtain ⟨_,v⟩ := path.sound
  simp [TermKernel.check,v.hosted,v.count]

/-- Raw one-based global reads at `9998+i+i` point to the certified
witness and target in the *final* heap, including after any relocations. -/
theorem Accept.slot (path : Accept m u left) (pos : 0 < i) (le : i ≤ u.mem 524286) :
    ∃ ds row, Verified m u left ds ∧ ds[i-1]? = some row ∧ Certified row ∧
      (commits (words m).tail)[i-1]? = some row.kind ∧
      Cells u (9998+i+i) ⟨row.witness,row.target⟩ := by
  obtain ⟨ds,v⟩ := path.sound
  rw [v.count] at le
  obtain ⟨row,hit,cert⟩ := v.checked.slot pos le
  refine ⟨ds,row,v,hit,cert,?_,?_⟩
  · rw [← v.kinds,List.getElem?_map,hit]; rfl
  · rw [show 9998+i+i = TermCompact.root (i-1+(i-1)) by unfold TermCompact.root; omega]
    exact v.layout.globals hit

/-- In particular opcode 8 certifies a proposition and a closed witness,
with the syntax decoded from the pair of actual root pointers. -/
theorem Accept.theorem_slot (path : Accept m u left)
    (thm : (commits (words m).tail)[i]? = some .thm) :
    ∃ target witness, Cells u (TermCompact.root (i+i)) ⟨witness,target⟩ ∧
      Typing [] target (.sort 0) ∧ Typing [] witness target := by
  obtain ⟨_,v⟩ := path.sound
  rw [← v.kinds,List.getElem?_map] at thm
  obtain ⟨row,hit,kind⟩ := Option.map_eq_some_iff.mp thm
  exact ⟨row.target,row.witness,v.layout.globals hit,
    (v.checked.mem (List.mem_of_getElem? hit)).theorem_typing kind⟩

end FormLang.Stage2.TermHeap
