import FormLang.Stage2.HostedProofCuts
import FormLang.Stage2.HostedProofPacketTerm

/-!
# Slot 21: `payload` to `invoke`

The sole port event here is the reset. Its reply is specified by `Reset`,
not an implementation proof of the service. All following words are copied
by the host source path. Neither a parser reply nor a caller verdict is an
input to the path.
-/
namespace FormLang.Stage2.HostedProof.Packet
open ProofDriver ProofJobs SelfHost SelfHost.Stage1

variable {h : RAM} {j : Job} {a n : Nat} {s : St}

private theorem clearGuest (pre : Payload h j a n s) :
    ∃ t e, Run B.payload s B.choose_packet t [e] ∧ Reset e ∧ Live h j a n t ∧
      t.regs R.text = textAt a j ∧ Guest t.mem (fun _ => 0) ∧ SameResults s.mem t.mem := by
  let m := reply s.mem 1 (fun _ => 0)
  refine ⟨serve (setReg s R.text (s.regs R.p)) m, ⟨1,Isa.upd s.mem 9999 1,m⟩,
    Run.assign trivial (Run.port rfl m trivial trivial Run.refl), reset s.mem, ?_, pre.p,
    guest_reply s.mem 1 (fun _ => 0),fun i hi => reply_low s.mem 1 (fun _ => 0)
      (by unfold ResultCell at hi; omega) (by unfold ResultCell at hi; omega)⟩
  refine pre.live.transport (fun _ lt off _ => reply_low s.mem 1 (fun _ => 0) lt off) ?_
  intro r hr
  have ne : r ≠ R.text := by rintro rfl; revert hr; decide
  exact ite_eq_right ne

private def routed (s : St) (limit : Nat) :=
  setReg (setReg s R.dst (s.regs R.base)) R.n limit

private theorem replace (s : St) (old limit : Nat) :
    setReg (routed s old) R.n limit = routed s limit := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hn : r = R.n <;> simp [routed,setReg,HostPort.setReg,hn]

private theorem route (ctx : Context h j a n) (live : Live h j a n s) :
    Run B.choose_packet s (if j.kind = 5 then B.affine_input else B.copy_text)
      (routed s (cap (large (h 12012)) j.kind)) [] := by
  refine Run.assign trivial (Run.assign trivial ?_)
  by_cases term : j.kind = 3
  · have hit := live.kind.trans term
    simp only [term,cap,ite_true,show (3 : Nat) ≠ 5 by decide,ite_false,← live.regs.budget]
    exact Run.yes (l := .copy_text) (decide_eq_true hit) trivial trivial Run.refl
  have skip : s.regs R.kind ≠ 3 := live.kind ▸ term
  refine Run.no (decide_eq_false skip) trivial trivial (Run.assign trivial ?_)
  change Run _ (setReg (routed s (s.regs R.budget)) R.n 131072) _ _ _
  rw [replace]
  by_cases affine : j.kind = 5
  · have hit := live.kind.trans affine
    rw [affine]
    exact Run.yes (l := .affine_input) (decide_eq_true hit) trivial trivial Run.refl
  have skip' : s.regs R.kind ≠ 5 := live.kind ▸ affine
  have logic : j.kind = 4 := by
    have good := ctx.valid
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    omega
  refine Run.no (decide_eq_false skip') trivial trivial (Run.assign trivial ?_)
  change Run _ (setReg (routed s 131072) R.n 262144) _ _ _
  rw [replace,logic]
  exact Run.jump (l := .copy_text) Run.refl

private def leading (h : RAM) (j : Job) : Cells :=
  if j.kind = 5 then counted (snapshot h).image else []

private structure Ready (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  live : Live h j a n s
  text : s.regs R.text = textAt a j
  limit : s.regs R.n = cap (large (h 12012)) j.kind
  dst : s.regs R.dst = 17301504 + (leading h j).length
  staged : Guest s.mem (write (fun _ => 0) 524288 (leading h j))

private theorem affineHeader (dst : s.regs R.dst = 17301504) :
    Run B.affine_input s B.copy_image
      (moving s (Isa.upd s.mem 17301504 (s.regs R.size)) 17301505 (s.regs R.image)) [] := by
  have off : s.regs R.dst ≠ 9999 := by omega
  have hi : s.regs R.dst < 33554432 := by omega
  have inc : s.regs R.dst + 1 < 2^64 := by omega
  change Run _ _ _ (moving s _ (17301504 + 1) _) _
  rw [← dst]
  exact Run.store off trivial trivial hi
    (Run.assign ⟨trivial,trivial,inc⟩ (Run.assign trivial (Run.label Run.refl)))

private theorem affine (ctx : Context h j a n) (live : Live h j a n s)
    (text : s.regs R.text = textAt a j) (limit : s.regs R.n = cap (large (h 12012)) j.kind)
    (dst : s.regs R.dst = 17301504) (clean : Guest s.mem (fun _ => 0)) (kind : j.kind = 5) :
    ∃ t, Run B.affine_input s B.copy_text t [] ∧ Ready h j a n t ∧ SameResults s.mem t.mem := by
  let m := Isa.upd s.mem 17301504 (s.regs R.size)
  have len : (snapshot h).image.length = s.regs R.size := read_length.trans live.regs.size.symm
  have small := (spans ctx.layout.bounded).1
  have rd : s.regs R.image + s.regs R.size ≤ 16777216 := by
    rw [live.regs.image,live.regs.size]
    exact (of_decide_eq_true ctx.layout.bounded).2.2.2.2.2.1
  have data : At m (s.regs R.image) (snapshot h).image := by
    have before : At s.mem (s.regs R.image) (snapshot h).image := by
      rw [live.regs.image]; exact live.keep.image ctx.layout
    exact At_upd_out before (.inr (by omega))
  have copy := copyImage s data (d := 17301505) (by rw [len]) rd (by decide) (by omega)
  refine ⟨_,Run.silentThen (affineHeader dst) copy,⟨?_,text,limit,?_,?_⟩,?_⟩
  · apply live.transport
    · intro i hi _ _
      change write m 17301505 (snapshot h).image i = s.mem i
      rw [write_out (.inl (by omega))]
      exact ite_eq_right (show i ≠ 17301504 by omega)
    · intro r hr
      have np : r ≠ R.p := by rintro rfl; revert hr; decide
      have nd : r ≠ R.dst := by rintro rfl; revert hr; decide
      exact (ite_eq_right np).trans (ite_eq_right nd)
  · change 17301505 + (snapshot h).image.length = _
    simp only [leading,kind,ite_true,counted,List.length_cons]; omega
  · change Guest (write m 17301505 (snapshot h).image) _
    unfold m
    rw [leading,ite_eq_left kind,← len]
    exact clean.write 524288 (counted (snapshot h).image)
  · intro i hi
    unfold ResultCell at hi
    change write m 17301505 (snapshot h).image i = s.mem i
    rw [write_out (.inl (by omega))]
    exact ite_eq_right (show i ≠ 17301504 by omega)

private theorem prepare (ctx : Context h j a n) (live : Live h j a n s)
    (text : s.regs R.text = textAt a j) (clean : Guest s.mem (fun _ => 0)) :
    ∃ t, Run B.choose_packet s B.copy_text t [] ∧ Ready h j a n t ∧ SameResults s.mem t.mem := by
  let u := routed s (cap (large (h 12012)) j.kind)
  have next : Live h j a n u := by
    refine live.transport (fun _ _ _ _ => rfl) ?_
    intro r hr
    have nn : r ≠ R.n := by rintro rfl; revert hr; decide
    have nd : r ≠ R.dst := by rintro rfl; revert hr; decide
    exact (ite_eq_right nn).trans (ite_eq_right nd)
  have path := route ctx live
  split at path
  · rename_i kind
    obtain ⟨t,copy,ready⟩ := affine ctx next text rfl live.regs.base clean kind
    exact ⟨t,Run.silentThen path copy,ready⟩
  · rename_i kind
    refine ⟨u,path,⟨next,text,rfl,?_,?_⟩,SameResults.refl⟩
    · rw [leading,ite_eq_right kind]; exact live.regs.base
    · rw [leading,ite_eq_right kind]; exact clean

private structure Scanned (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  live : Live h j a n s
  text : s.regs R.text = textAt a j
  stop : s.regs R.stop = stopAt a j
  dst : s.regs R.dst = 17301504 + (leading h j).length + j.text.length
  staged : Guest s.mem (write (fun _ => 0) 524288 (leading h j ++ (j.text ++ [0])))

private theorem scan (ctx : Context h j a n) (pre : Ready h j a n s) :
    ∃ t, Run B.copy_text s B.parse t [] ∧ Scanned h j a n t ∧ SameResults s.mem t.mem := by
  have good := ctx.valid
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at good
  have ascii : ∀ x ∈ j.text, 1 ≤ x ∧ x ≤ 127 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp good.2 x hx)
  have data : At s.mem (s.regs R.text) (j.text ++ [0]) := by
    rw [pre.text]; exact ctx.text pre.live.keep
  have more : s.regs R.text + j.text.length < s.regs R.end := by
    rw [pre.text,pre.live.regs.end]; exact ctx.hi
  have rd : s.regs R.end ≤ 16777216 := by
    rw [pre.live.regs.end]; exact (of_decide_eq_true ctx.layout.bounded).2.1
  have len : j.text.length ≤ s.regs R.n := by rw [pre.limit]; exact good.1.1.2.2.2.2.2.2
  have limit : s.regs R.n ≤ 786432 := by
    rw [pre.limit,cap]
    split
    · cases large (h 12012) <;> decide
    · split <;> decide
  have head : (leading h j).length ≤ 524289 := by
    have := (spans ctx.layout.bounded).1
    unfold leading
    split
    · rw [counted,List.length_cons]; omega
    · decide
  have low : 16777216 ≤ s.regs R.dst := by rw [pre.dst]; omega
  have path := copyText s data ascii more rd len (by omega) low (by rw [pre.dst]; omega)
  refine ⟨_,path,⟨?_,pre.text,congrArg (· + j.text.length) pre.text,
    congrArg (· + j.text.length) pre.dst,?_⟩,?_⟩
  · apply pre.live.transport
    · intro i hi _ _
      exact write_out (addr := s.regs R.dst) (w := j.text ++ [0]) (.inl (by omega))
    · intro r hr
      have ns : r ≠ R.stop := by rintro rfl; revert hr; decide
      have nd : r ≠ R.dst := by rintro rfl; revert hr; decide
      have nc : r ≠ R.ch := by rintro rfl; revert hr; decide
      exact (ite_eq_right ns).trans ((ite_eq_right nd).trans (ite_eq_right nc))
  · change Guest (write s.mem (s.regs R.dst) (j.text ++ [0])) _
    rw [writeAppend _ 524288 (leading h j),pre.dst,show 17301504 + (leading h j).length =
      16777216 + (524288 + (leading h j).length) by omega]
    exact pre.staged.write _ _
  · intro i hi
    unfold ResultCell at hi
    exact write_out (addr := s.regs R.dst) (w := j.text ++ [0]) (.inl (by omega))

private theorem parse (ctx : Context h j a n) (pre : Scanned h j a n s) :
    ∃ t, Run B.parse s B.invoke t [] ∧ Invoke h j a n t ∧ SameResults s.mem t.mem := by
  let u := setReg s R.job (s.regs R.stop + 1)
  have next : s.regs R.stop + 1 = nextAt a j := congrArg (· + 1) pre.stop
  have live : Live h j a n u := by
    refine pre.live.transport (fun _ _ _ _ => rfl) ?_
    intro r hr
    have ne : r ≠ R.job := by rintro rfl; revert hr; decide
    exact ite_eq_right ne
  have active : Active h j a n u := ⟨live,next,pre.text,pre.stop⟩
  have nonempty : s.regs R.stop ≠ s.regs R.text := by
    have good := ctx.valid
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    rw [pre.stop,pre.text,stopAt]; omega
  have word : s.regs R.stop + 1 < 2^64 := by
    have := ctx.hi
    have := ctx.layout.end_bound
    omega
  have path : Run B.parse s (if j.kind = 3 then B.term_input else B.invoke) u [] := by
    refine Run.no (decide_eq_false nonempty) trivial trivial (Run.assign ⟨trivial,trivial,word⟩ ?_)
    split
    · rename_i kind
      exact Run.no (decide_eq_false (not_not_intro (pre.live.kind.trans kind))) trivial trivial Run.refl
    · rename_i kind
      have skip : s.regs R.kind ≠ 3 := pre.live.kind ▸ kind
      exact Run.yes (l := .invoke) (decide_eq_true skip) trivial trivial Run.refl
  split at path
  · rename_i kind
    have empty : leading h j = [] := by simp [leading,kind]
    have dst : u.regs R.dst = 17301504 + j.text.length := by
      change s.regs R.dst = _; rw [pre.dst,empty]; rfl
    have mem := pre.staged
    rw [empty,List.nil_append] at mem
    obtain ⟨t,last,post⟩ := term ctx active kind dst mem
    exact ⟨t,Run.silentThen path last,post⟩
  · rename_i special
    refine ⟨u,path,⟨active,?_⟩,SameResults.refl⟩
    have eq : packet (snapshot h) j = leading h j ++ (j.text ++ [0]) := by
      rw [packet,ite_eq_right special,leading]; split <;> rfl
    rw [eq]; exact pre.staged

/-- Clear the previous guest and stage exactly the parser packet for this
job. The input spans come from the original host, while the reads and
stores in the path are over the changing, shared address space. -/
theorem payload (ctx : Context h j a n) (pre : Payload h j a n s) :
    ∃ t e, Run B.payload s B.invoke t [e] ∧ Reset e ∧ Invoke h j a n t ∧ SameResults s.mem t.mem := by
  obtain ⟨u,e,first,reset,live,text,clean,f₁⟩ := clearGuest pre
  obtain ⟨v,header,ready,f₂⟩ := prepare ctx live text clean
  obtain ⟨w,body,scanned,f₃⟩ := scan ctx ready
  obtain ⟨t,last,post,f₄⟩ := parse ctx scanned
  exact ⟨t,e,Run.thenSilent first (Run.silentThen header (Run.silentThen body last)),reset,post,
    f₁.trans (f₂.trans (f₃.trans f₄))⟩

end FormLang.Stage2.HostedProof.Packet
