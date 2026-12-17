import FormLang.Stage2.ModuleGuestSafeTrie

/-! Safe identifier scanning. The `p = start` rejection is what licenses
the later node accesses: at least one successful lookup has occurred. -/
namespace FormLang.Stage2.ModuleGuest.Safety

structure Found (r : Row) (src s : St) : Prop where
  frame : OK r (s.regs R.p) s
  keep : Kept src s
  beginAt : src.regs R.p ≤ s.regs R.start
  word : s.regs R.start < s.regs R.link
  endAt : s.regs R.link ≤ s.regs R.p
  punct : s.regs R.p < r.stop
  node : Node (s.regs R.heap) (s.regs R.node)

def Punctuation (r : Row) (src : St) := ∀ {s : St}, Found r src s → Guard B.punctuation s

variable {r : Row} {src s : St}

private theorem separator (ok : OK r (s.regs R.p) s) (keep : Kept src s)
    (lo : src.regs R.p ≤ s.regs R.start) (word : s.regs R.start < s.regs R.link)
    (endAt : s.regs R.link ≤ s.regs R.p) (node : Node (s.regs R.heap) (s.regs R.node))
    (tail : Punctuation r src) : Guard B.separator s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => .missing) ?_
    intro more
    mod_test more
    have := ok.stop
    have := r.cap
    refine .either (by mod_bounds) (tail ⟨ok,keep,lo,word,endAt,by omega,node⟩) ?_
    refine .assign (by mod_bounds) (.jump ?_)
    exact ih (r.stop - (s.regs R.p+1)) (by omega) (ok.mono (Nat.le_succ _)) keep lo word
      (Nat.le_succ_of_le endAt) node rfl

private theorem name_done (ok : OK r (s.regs R.p) s) (keep : Kept src s)
    (lo : src.regs R.p ≤ s.regs R.start) (pos : s.regs R.start ≤ s.regs R.p)
    (live : s.regs R.start < s.regs R.p → Node (s.regs R.heap) (s.regs R.node))
    (tail : Punctuation r src) : Guard B.name_done s := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => .missing) ?_
  intro distinct
  mod_test distinct
  have word : s.regs R.start < s.regs R.p := by omega
  exact .assign trivial (.label (separator ok keep lo word (Nat.le_refl _) (live word) tail))

private theorem identifier (fromLine : r.line ≤ src.regs R.p) (ok : OK r (s.regs R.p) s)
    (keep : Kept src s) (lo : src.regs R.p ≤ s.regs R.start) (pos : s.regs R.start ≤ s.regs R.p)
    (hi : s.regs R.p ≤ r.stop) (link : Link (s.regs R.heap) (s.regs R.link))
    (live : s.regs R.start < s.regs R.p → Node (s.regs R.heap) (s.regs R.node))
    (tail : Punctuation r src) : Guard B.identifier s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => name_done ok keep lo pos live tail) ?_
    intro diff
    mod_test diff
    have := ok.stop
    have cap := r.cap
    have left := r.left
    have lt : s.regs R.p < r.stop := by omega
    have next : Child r src (s.regs R.start) (s.regs R.p) := by
      intro t good held start p node
      have := good.limit lt
      have := node.2.1
      refine .assign (by mod_bounds) (.assign (by mod_bounds) (.jump ?_))
      have child : Link (t.regs R.heap) (t.regs R.node+2) := by
        unfold Node at node; unfold Link; omega
      have score : OK r (t.regs R.p+1) t := p.symm ▸ good
      have later : t.regs R.start ≤ t.regs R.p+1 := by omega
      have within : t.regs R.p+1 ≤ r.stop := by omega
      exact ih (r.stop - (t.regs R.p+1)) (by omega) score held (show src.regs R.p ≤ t.regs R.start by omega)
        later within child (fun _ => node) rfl
    let u := setReg s R.ch (s.mem (s.regs R.p))
    have hit : Guard B.lookup u := lookup ok keep (show r.base ≤ s.regs R.p by omega) lt link next
    have done : Guard B.name_done u := name_done ok keep lo pos live tail
    refine .assign (by mod_bounds) ?_
    iterate 3
      refine .either ⟨trivial,trivial⟩ hit (.either ⟨trivial,trivial⟩ done ?_)
    exact .either ⟨trivial,trivial⟩ done (.label hit)

private theorem spaces (fromLine : r.line ≤ src.regs R.p) (ok : OK r (s.regs R.p) s)
    (keep : Kept src s) (lo : src.regs R.p ≤ s.regs R.p) (tail : Punctuation r src) :
    Guard B.name_space s := by
  induction fuel : r.stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => .missing) ?_
    intro more
    mod_test more
    have := ok.stop
    have := r.cap
    have le : s.regs R.p ≤ r.stop := by omega
    refine .either (by mod_bounds) ?_ (.assign (by mod_bounds) (.jump ?_))
    · exact .assign trivial (.assign trivial (.label (identifier fromLine ok keep lo (Nat.le_refl _)
        le (.inl rfl) (fun h => (Nat.lt_irrefl _ h).elim) tail)))
    · exact ih (r.stop - (s.regs R.p+1)) (by omega) (ok.mono (Nat.le_succ _)) keep
        (Nat.le_succ_of_le lo) rfl

theorem name_space (fromLine : r.line ≤ s.regs R.p) (ok : OK r (s.regs R.p) s)
    (tail : Punctuation r s) : Guard B.name_space s :=
  spaces fromLine ok (Caller.refl s) (Nat.le_refl _) tail

end FormLang.Stage2.ModuleGuest.Safety
