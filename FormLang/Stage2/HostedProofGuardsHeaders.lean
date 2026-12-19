import FormLang.Stage2.HostedProofFrame
import FormLang.Stage2.HostedProofGuardsLoops

/-! Slot 21 header tests on a completely arbitrary parser reply. `Stage`
here records the registers and live memory only. In particular it says
nothing about length, header, opcodes, ISA equality, or acceptance. -/
namespace FormLang.Stage2.HostedProof.Guards
open SelfHost ProofDriver ProofJobs

variable {h : RAM} {io : Ports} {j : Job} {a n : Nat} {s : St}

def Pass (h : RAM) (io : Ports) (j : Job) : Prop :=
  guardFrame (large (h 12012)) (snapshot h).image j (parsed h io j 524285) (frame h io j) = true

private theorem source (pre : Stage h io j a n s) : s.regs R.src ≤ 18874368 := by
  rw [pre.src,src]; split <;> decide

/-- The host window contains the reported slice *after* its extent has
been tested. A returning guest need not publish a bounded length. -/
private theorem contents (pre : Stage h io j a n s) (bound : (frame h io j).length ≤ 1048577) :
    At s.mem (s.regs R.src) (frame h io j) := by
  intro k hk
  have cap := source pre
  rw [pre.src] at cap ⊢
  rw [Nat.add_assoc,pre.result _ (by omega)]
  exact frame_at k hk

theorem logic (pre : Stage h io j a n s) (term : j.kind ≠ 3) (affine : j.kind ≠ 5) :
    Tested B.logic_frame B.stage s (Pass h io j) := by
  unfold Pass
  rw [logic_iff term affine]
  dsimp only
  refine Tested.branch (miss_lt pre.words rfl) trivial trivial fun lo => ?_
  refine Tested.branch (miss_gt pre.words rfl) trivial trivial fun hi => ?_
  have here := contents pre (by omega)
  have cap := source pre
  have safe : s.regs R.src < 33554432 := by omega
  have one : s.regs R.src + 1 < 33554432 := by omega
  have add : s.regs R.src + 1 < 2^64 := by omega
  refine Tested.assign (.inl rfl) ⟨trivial,safe⟩ (cell (i := 0) here (by omega)) ?_
  refine Tested.branch (miss_zero _) trivial trivial fun _ => ?_
  refine Tested.branch (miss_gt rfl rfl) trivial trivial fun count => ?_
  refine Tested.assign (.inr (.inr rfl)) ⟨⟨trivial,trivial,add⟩,one⟩
    (cell (i := 1) here (by omega)) ?_
  let x := (frame h io j)[0]?.getD 0
  have low₁ : 524290 + x < 2^64 := by omega
  have low₂ : 524290 + x + x < 2^64 := by omega
  have low₃ : 524290 + x + x + x < 2^64 := by omega
  refine Tested.branch (miss_lt rfl rfl) trivial
    ⟨⟨⟨trivial,trivial,low₁⟩,trivial,low₂⟩,trivial,low₃⟩ fun _ => ?_
  have words := pre.words
  have top : 524288 + s.regs R.words < 2^64 := by omega
  have rhs : 524288 + s.regs R.words - 3 = 524288 + (frame h io j).length - 3 := by rw [words]
  exact Tested.last (miss_gt rfl rhs) trivial ⟨⟨trivial,trivial,top⟩,trivial⟩
    (Run.jump (l := .stage) Run.refl)

theorem term (pre : Stage h io j a n s) (kind : j.kind = 3) :
    Tested B.term_frame B.end_actions.tail s (Pass h io j) := by
  unfold Pass
  rw [term_iff kind]
  dsimp only
  have base := pre.live.regs.base
  have read : s.mem (s.regs R.base - 3) = parsed h io j 524285 := by
    rw [base]; exact pre.result 524285 (by decide)
  have small : s.regs R.base - 3 < 33554432 := by omega
  refine Tested.branch (miss_ne read pre.live.count) ⟨⟨trivial,trivial⟩,small⟩ trivial fun _ => ?_
  refine Tested.branch (miss_lt pre.words rfl) trivial trivial fun lo => ?_
  refine Tested.branch (miss_gt pre.words rfl) trivial trivial fun hi => ?_
  have here := contents pre hi
  have cap := source pre
  have safe : s.regs R.src < 33554432 := by omega
  refine Tested.assign (.inl rfl) ⟨trivial,safe⟩ (cell (i := 0) here (by omega)) ?_
  refine Tested.branch (miss_gt rfl rfl) trivial trivial fun count => ?_
  refine Tested.branch (miss_gt rfl pre.live.regs.budget) trivial trivial fun _ => ?_
  let x := (frame h io j)[0]?.getD 0
  have twice : x + x < 2^64 := by omega
  have plus : x + x + 1 < 2^64 := by omega
  refine Tested.branch (miss_ne rfl pre.words) ⟨⟨trivial,trivial,twice⟩,trivial,plus⟩ trivial
    fun len => ?_
  have words := pre.words
  have room : s.regs R.src + s.regs R.words ≤ 33554432 := by omega
  rw [← pre.live.count]
  exact begin_actions here words lo len room

theorem Same.stage {t : St} (same : Same s t) (pre : Stage h io j a n s) :
    Stage h io j a n t := by
  refine ⟨pre.toActive.transport (fun i _ _ _ _ => congrFun same.mem i) ?_,?_,
    (same.reg R.parser (by decide) (by decide) (by decide)).trans pre.parser,
    (same.reg R.src (by decide) (by decide) (by decide)).trans pre.src,
    (same.reg R.words (by decide) (by decide) (by decide)).trans pre.words,?_⟩
  · intro r hr
    refine same.reg r ?_ ?_ ?_
    all_goals rintro rfl; revert hr; decide
  · rw [same.mem]; exact pre.result
  · rw [same.mem]; exact pre.error

private theorem affine_bounds (ctx : Context h j a n) (pre : Stage h io j a n s) :
    s.regs R.size = (snapshot h).image.length ∧ (snapshot h).image.length ≤ 524288 ∧
    s.regs R.stop ≤ 2048576 ∧ s.regs R.stop = s.regs R.text + j.text.length ∧
    3 + s.regs R.size < 2^64 := by
  have small := ctx.layout.image_bound
  refine ⟨?_,(spans ctx.layout.bounded).1,?_,?_,?_⟩
  · rw [pre.live.regs.size,snapshot,read_length]
  · rw [pre.stop]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans ctx.hi ctx.layout.end_bound)
  · rw [pre.stop,pre.text]; rfl
  · rw [pre.live.regs.size]; omega

/-- The second count is loaded only after the first has been checked,
doubled twice, and found to match the original image size. -/
private theorem affine_rows (ctx : Context h j a n) (pre : Stage h io j a n s)
    (here : At s.mem (s.regs R.src) (frame h io j)) (lo : 3 ≤ (frame h io j).length)
    (nonempty : 0 < (snapshot h).image.length) :
    Tested (B.affine_frame.drop 8) B.record_affine s
      (let y := (frame h io j)[1]?.getD 0
       0 < y ∧ y ≤ j.text.length ∧ (frame h io j).length = 3 + (snapshot h).image.length + 2 * y ∧
       (frame h io j)[2]?.getD 0 ≤ 26 ∧
       ((frame h io j).drop 3).take (snapshot h).image.length = (snapshot h).image) := by
  dsimp only
  have cap := source pre
  obtain ⟨size,small,stop,text,h₁⟩ := affine_bounds ctx pre
  have one : s.regs R.src + 1 < 33554432 := by omega
  have add : s.regs R.src + 1 < 2^64 := by omega
  refine Tested.assign (.inl rfl) ⟨⟨trivial,trivial,add⟩,one⟩ (cell (i := 1) here (by omega)) ?_
  refine Tested.branch (miss_zero _) trivial trivial fun _ => ?_
  refine Tested.branch (miss_gt rfl (show s.regs R.stop - s.regs R.text = j.text.length by omega))
    trivial ⟨trivial,trivial⟩ fun bound => ?_
  let y := (frame h io j)[1]?.getD 0
  have add₁ : 3 + s.regs R.size + y < 2^64 := by omega
  have add₂ : 3 + s.regs R.size + y + y < 2^64 := by omega
  have rhs : 3 + s.regs R.size + y + y = 3 + (snapshot h).image.length + 2 * y := by omega
  refine Tested.branch (miss_ne pre.words rhs) trivial
    ⟨⟨⟨trivial,trivial,h₁⟩,trivial,add₁⟩,trivial,add₂⟩ fun len => ?_
  have two : s.regs R.src + 2 < 33554432 := by omega
  have plus : s.regs R.src + 2 < 2^64 := by omega
  refine Tested.branch (miss_gt (cell (i := 2) here (by omega)) rfl)
    ⟨⟨trivial,trivial,plus⟩,two⟩ trivial fun _ => ?_
  have orig : At s.mem (s.regs R.image) (snapshot h).image := by
    rw [pre.live.regs.image]; exact pre.live.keep.image ctx.layout
  have imageRoom : s.regs R.image + s.regs R.size ≤ 16777216 := by
    rw [pre.live.regs.image,ctx.layout.image]; omega
  have srcRoom : s.regs R.src + 3 + s.regs R.size ≤ 33554432 := by omega
  have exactSize : (((frame h io j).drop 3).take (snapshot h).image.length).length =
      (snapshot h).image.length := by rw [List.length_take,List.length_drop]; omega
  exact begin_compare (isa_cells here) orig exactSize nonempty size srcRoom imageRoom

theorem affine (ctx : Context h j a n) (pre : Stage h io j a n s) (kind : j.kind = 5) :
    Tested B.affine_frame.tail B.record_affine s (Pass h io j) := by
  unfold Pass
  rw [affine_iff kind]
  dsimp only
  refine Tested.branch (miss_lt pre.words rfl) trivial trivial fun lo => ?_
  obtain ⟨size,small,stop,text,h₁⟩ := affine_bounds ctx pre
  have h₂ : 3 + s.regs R.size + s.regs R.stop < 2^64 := by omega
  have h₃ : 3 + s.regs R.size + s.regs R.stop - s.regs R.text + s.regs R.stop < 2^64 := by omega
  have limit : 3 + s.regs R.size + s.regs R.stop - s.regs R.text + s.regs R.stop - s.regs R.text =
      3 + (snapshot h).image.length + 2 * j.text.length := by omega
  refine Tested.branch (miss_gt pre.words limit) trivial
    ⟨⟨⟨⟨⟨trivial,trivial,h₁⟩,trivial,h₂⟩,trivial⟩,trivial,h₃⟩,trivial⟩ fun hi => ?_
  have valid : extent j (snapshot h).image.length (frame h io j).length = true := by
    simp only [extent,kind,show (5 : Nat) ≠ 3 by decide,ite_false,ite_true,decide_eq_true_eq]
    exact ⟨lo,hi⟩
  have here := contents pre (room ctx.valid small valid).2
  have cap := source pre
  have safe : s.regs R.src < 33554432 := by omega
  refine Tested.assign (.inl rfl) ⟨trivial,safe⟩ (cell (i := 0) here (by omega)) ?_
  refine Tested.branch (miss_zero _) trivial trivial fun pos => ?_
  refine Tested.branch (miss_gt rfl rfl) trivial trivial fun count => ?_
  let x := (frame h io j)[0]?.getD 0
  have twice : x + x < 2^64 := by omega
  have four : x + x + (x + x) < 2^64 := by omega
  refine Tested.assign (.inl rfl) ⟨trivial,trivial,twice⟩ rfl ?_
  refine Tested.branch (miss_ne (show x + x + (x+x) = 4*x by omega) size)
    ⟨trivial,trivial,four⟩ trivial fun mult => ?_
  let t := setReg (setReg s R.n x) R.n (x+x)
  have same : Same s t := Same.trans (.scratch (.inl rfl)) (.scratch (.inl rfl))
  exact affine_rows ctx (same.stage pre) here lo (by omega)

end FormLang.Stage2.HostedProof.Guards
