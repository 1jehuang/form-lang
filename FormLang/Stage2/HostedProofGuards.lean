import FormLang.Stage2.HostedProofCuts
import FormLang.Stage2.HostedProofReceipts

/-! Execution from `invoke` to `stage`, `parse_error` or `halt`. The one
external event requests a parser at the slot derived from the actual kind
register, with the complete staged input. Its guest response is arbitrary.
No checker event or successful caller result is part of the hypotheses. -/
namespace FormLang.Stage2.HostedProof.Guards
open SelfHost ProofDriver ProofJobs

variable {h : RAM} {io : Ports} {j : Job} {a n : Nat} {s : St}

private structure Returned (h : RAM) (io : Ports) (j : Job) (a n : Nat) (s : St) : Prop
    extends Active h j a n s where
  result : Guest s.mem (parsed h io j)
  slot : s.regs R.parser = parser j.kind

private theorem issue (io : Ports) (ctx : Context h j a n) (pre : Invoke h j a n s) :
    ∃ t e, Dispatch (parser j.kind) (parserInput h j) (parsed h io j) e ∧
      Run B.invoke s B.returned t [e] ∧ Returned h io j a n t ∧ SameResults s.mem t.mem := by
  let cmd := parser j.kind
  let m := Isa.upd (Isa.upd s.mem 17301500 (h 12012)) 17301503 0
  let g := parsed h io j
  let t := serve (setReg s R.parser cmd) (reply m cmd g)
  refine ⟨t,_,dispatch (parser_staged pre) cmd g,?_,
    ⟨pre.toActive.transport ?_ ?_,guest_reply m cmd g,rfl⟩,?_⟩
  · have kind := pre.live.kind
    have valid := ctx.valid
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    have first : 4 + s.regs R.kind < 2^64 := by omega
    have second : 4 + s.regs R.kind + s.regs R.kind < 2^64 := by omega
    refine Run.assign ⟨⟨trivial,trivial,first⟩,trivial,second⟩ ?_
    change Run B.select_parser (setReg s R.parser (parser (s.regs R.kind))) B.returned t _
    rw [kind]
    have base := pre.live.regs.base
    have off₁ : s.regs R.base - 4 ≠ 9999 := by omega
    have off₂ : s.regs R.base - 1 ≠ 9999 := by omega
    have safe₁ : s.regs R.base - 4 < 33554432 := by omega
    have safe₂ : s.regs R.base - 1 < 33554432 := by omega
    refine Run.store off₁ ⟨trivial,trivial⟩ ⟨trivial,show 12012 < 33554432 by decide⟩ safe₁ ?_
    refine Run.store off₂ ⟨trivial,trivial⟩ trivial safe₂ ?_
    change Run B.select_parser.tail.tail
      (store (store (setReg s R.parser cmd) (s.regs R.base - 4) (s.mem 12012))
        (s.regs R.base - 1) 0) B.returned t _
    rw [base,pre.live.keep.sel]
    exact Run.port rfl (reply m cmd g) trivial trivial Run.refl
  · intro i hi off _ _
    change reply m cmd g i = s.mem i
    rw [reply_low _ _ _ hi off]
    unfold m
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  · intro r hr
    refine ite_eq_right ?_
    rintro rfl; revert hr; decide
  · intro i hi
    unfold ResultCell at hi
    change reply m cmd g i = s.mem i
    rw [reply_low _ _ _ (by omega) (by omega)]
    unfold m
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]

private def Clean (h : RAM) (io : Ports) (j : Job) :=
  parsed h io j 524287 ≠ 0 ∧ parsed h io j 524286 = 0

/-- Zero words take the first `parse_error` edge, before writing 3. The
other parser fault is tested after that write, against the same reply. -/
private theorem returned (pre : Returned h io j a n s) :
    ∃ t, (precheck h io j = 2 ∧ Run B.returned s B.parse_error t [] ∧ ParseError h io j a n t) ∨
      (Clean h io j ∧ Run B.returned s B.frame t [] ∧ Returned h io j a n t ∧
       t.regs R.words = (frame h io j).length ∧ t.regs R.src = 17825792 ∧ t.mem 12006 = 3 ∧
       SameResults s.mem t.mem) := by
  let u := setReg s R.words (s.mem (s.regs R.base - 1))
  have atU : Active h j a n u := by
    refine pre.toActive.transport (fun _ _ _ _ _ => rfl) ?_
    intro r hr; refine ite_eq_right ?_; rintro rfl; revert hr; decide
  have base := pre.live.regs.base
  have words : u.regs R.words = parsed h io j 524287 := by
    change s.mem (s.regs R.base - 1) = _
    rw [base]; exact pre.result 524287 (by decide)
  have safe : s.regs R.base - 1 < 33554432 := by omega
  by_cases zero : parsed h io j 524287 = 0
  · refine ⟨u,.inl ⟨ite_eq_left (.inl zero),?_,atU,pre.result⟩⟩
    exact Run.assign ⟨⟨trivial,trivial⟩,safe⟩ (Run.yes (l := .parse_error)
      (decide_eq_true (words.trans zero)) trivial trivial Run.refl)
  have miss : u.regs R.words ≠ 0 := words ▸ zero
  let v := setReg (store u 12006 3) R.src (s.regs R.base + 524288)
  have head : Run B.returned s B.validate.tail.tail v [] := by
    have add : s.regs R.base + 524288 < 2^64 := by omega
    exact Run.assign ⟨⟨trivial,trivial⟩,safe⟩ (Run.no (decide_eq_false miss) trivial trivial
      (Run.store (show 12006 ≠ 9999 by decide) trivial trivial (show 12006 < 33554432 by decide)
        (Run.assign ⟨trivial,trivial,add⟩ Run.refl)))
  have atV : Active h j a n v := by
    refine atU.transport (fun _ _ _ off _ => ite_eq_right off) ?_
    intro r hr; refine ite_eq_right ?_; rintro rfl; revert hr; decide
  have guest : Guest v.mem (parsed h io j) := pre.result.low (k := 12006) (by decide) 3
  have code : v.mem (v.regs R.base - 2) = parsed h io j 524286 := by
    rw [atV.live.regs.base]; exact guest 524286 (by decide)
  have small : v.regs R.base - 2 < 33554432 := by rw [atV.live.regs.base]; decide
  by_cases good : parsed h io j 524286 = 0
  · refine ⟨v,.inr ⟨⟨zero,good⟩,?_,⟨atV,guest,pre.slot⟩,words.trans frame_length.symm,?_,rfl,?_⟩⟩
    · exact Run.silentThen head (Run.no ((miss_ne code rfl).mpr good)
        ⟨⟨trivial,trivial⟩,small⟩ trivial Run.refl)
    · change s.regs R.base + 524288 = _; rw [base]
    · intro i hi; unfold ResultCell at hi; exact ite_eq_right (show i ≠ 12006 by omega)
  · refine ⟨v,.inl ⟨ite_eq_left (.inr good),?_,atV,guest⟩⟩
    have fault : v.mem (v.regs R.base - 2) ≠ 0 := code ▸ good
    exact Run.silentThen head (Run.yes (l := .parse_error) (decide_eq_true fault)
      ⟨⟨trivial,trivial⟩,small⟩ trivial Run.refl)

/-- Select the frame address in the source. Only the affine edge overwrites
`src`. `Stage` here is just the register and memory invariant for `Tested`. -/
private theorem route (ctx : Context h j a n) (pre : Returned h io j a n s)
    (words : s.regs R.words = (frame h io j).length) (address : s.regs R.src = 17825792)
    (error : s.mem 12006 = 3) :
    ∃ q t, Run B.frame s q t [] ∧ t.mem = s.mem ∧ Stage h io j a n t ∧
      Tested q (receipt j.kind) t (Pass h io j) := by
  have normal (ne : j.kind ≠ 5) : Stage h io j a n s := by
    refine ⟨pre.toActive,pre.result,pre.slot,?_,words,error⟩
    rw [src,ite_eq_right ne]; exact address
  have k := pre.live.kind
  by_cases three : j.kind = 3
  · have st := normal (by omega)
    rw [receipt,ite_eq_left three]
    exact ⟨B.term_frame,s,Run.yes (l := .term_frame) (decide_eq_true (k.trans three))
      trivial trivial Run.refl,rfl,st,term st three⟩
  have miss : s.regs R.kind ≠ 3 := k ▸ three
  by_cases five : j.kind = 5
  · let t := setReg s R.src (s.regs R.base + 1572864)
    have st : Stage h io j a n t := by
      refine ⟨pre.toActive.transport (fun _ _ _ _ _ => rfl) ?_,pre.result,pre.slot,?_,words,error⟩
      · intro r hr; refine ite_eq_right ?_; rintro rfl; revert hr; decide
      · change s.regs R.base + 1572864 = _
        rw [pre.live.regs.base,src,ite_eq_left five]
    have add : s.regs R.base + 1572864 < 2^64 := by rw [pre.live.regs.base]; decide
    rw [receipt,ite_eq_right three,ite_eq_left five]
    refine ⟨B.affine_frame.tail,t,?_,rfl,st,affine ctx st five⟩
    exact Run.no (decide_eq_false miss) trivial trivial (Run.yes (l := .affine_frame)
      (decide_eq_true (k.trans five)) trivial trivial (Run.assign ⟨trivial,trivial,add⟩ Run.refl))
  · have other : s.regs R.kind ≠ 5 := k ▸ five
    rw [receipt,ite_eq_right three,ite_eq_right five]
    exact ⟨B.logic_frame,s,Run.no (decide_eq_false miss) trivial trivial
      (Run.no (decide_eq_false other) trivial trivial Run.refl),rfl,normal five,
      logic (normal five) three five⟩

private theorem bad (ok : Clean h io j) (fail : ¬Pass h io j) : precheck h io j = 3 := by
  have clean : ¬ (parsed h io j 524287 = 0 ∨ parsed h io j 524286 ≠ 0) :=
    fun h => h.elim ok.1 (fun ne => ne ok.2)
  unfold precheck
  dsimp only
  unfold Pass at fail
  rw [ite_eq_right clean,ite_eq_right fail,ite_self]

/-- The parser invocation and all three frame validations, for every
returning guest. The call includes its command store and exact input.
Parser diagnostics remain in the guest window at `parse_error`. Frame
faults already carry the complete seven-word stopped status. -/
theorem invoke (io : Ports) (ctx : Context h j a n) (pre : Invoke h j a n s) :
    ∃ t e, Dispatch (parser j.kind) (parserInput h j) (parsed h io j) e ∧
      ((precheck h io j = 0 ∧ Run B.invoke s B.stage t [e] ∧ Stage h io j a n t ∧
        SameResults (mark h io s.mem j) t.mem) ∨
       (precheck h io j = 2 ∧ Run B.invoke s B.parse_error t [e] ∧ ParseError h io j a n t) ∨
       (precheck h io j = 3 ∧ Run B.invoke s B.halt t [e] ∧ Stopped h j a n (badFrame j) t)) := by
  obtain ⟨u,e,call,path,reply,issued⟩ := issue io ctx pre
  obtain ⟨v,⟨fault,toError,err⟩ | ⟨ok,next,live,words,address,error,received⟩⟩ := returned reply
  · exact ⟨v,e,call,.inr (.inl ⟨fault,Run.thenSilent path toError,err⟩)⟩
  obtain ⟨q,t,branches,unchanged,state,z,same,tests⟩ := route ctx live words address error
  have start := Run.thenSilent (Run.thenSilent path next) branches
  have post := same.stage state
  rcases tests with ⟨pass,stage⟩ | ⟨fail,halt⟩
  · obtain ⟨w,save,ready,result⟩ := record ctx post pass
    refine ⟨w,e,call,.inl ⟨precheck_iff.mpr ⟨ok.1,ok.2,pass⟩,
      Run.thenSilent start (Run.silentThen stage save),ready,?_⟩⟩
    rw [result,same.mem,unchanged]
    exact mark_frame h io j (issued.trans received)
  · exact ⟨z,e,call,.inr (.inr ⟨bad ok fail,Run.thenSilent start halt,
      post.toActive.stopped post.error⟩)⟩

end FormLang.Stage2.HostedProof.Guards
