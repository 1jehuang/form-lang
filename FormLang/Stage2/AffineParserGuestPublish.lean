import FormLang.Stage2.AffineParserGuestTerms

/-! From destination through publication. The three word header is
written in two phases, around the term loop. Neither the status nor any
cell of the published frame is taken from an initial RAM assumption. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost SelfHost.Stage1

/-- At a successful return, the *reported* length is exactly the length
of the complete frame beginning at word 2097152. -/
def Published (m : Mem) (f : Frame) :=
  m 524287 = f.words.length ∧ m 524286 = 0 ∧ At m 2097152 f.words

/-- The image in this invariant is the unchanged body copied by the
instruction loop, excluding the three still-unwritten header words. -/
structure Payload (s : St) (code : List Op) : Prop where
  zero : s.mem 524287 = 0
  data : At s.mem 2097155 (Isa.assemble (code.map Op.instr))
  count : s.regs R.count = code.length
  out : s.regs R.out = 2097155 + (Isa.assemble (code.map Op.instr)).length

variable {s t u : St} {code : List Op} {r : Reg} {ts : List Term}

private theorem Started.rows (x : Started s t r) (ws : List Token) {p : Nat} (lo : 524288 ≤ p)
    (h : Rows s.mem p ws) : Rows t.mem p ws := by
  induction ws generalizing p with
  | nil => trivial
  | cons w ws ih =>
    have row := h.1
    have := row.table
    have same := x.keep p lo (by omega)
    refine ⟨⟨row.table,by rw [same]; exact row.low,by rw [same]; exact row.high,
      by rw [x.keep _ (by omega) (by omega),same]; exact row.stop,?_,row.ne,row.shape⟩,
      ih (by omega) h.2⟩
    rw [same]
    have := row.low
    have := row.high
    exact At_frame row.data fun i a b => x.keep i (by omega) (by omega)

private def done (s : St) :=
  let t := store (store s 2097152 (s.regs R.count)) 2097153 (s.regs R.terms)
  store (store t 524286 0) 524287 (s.regs R.out-2097152)

private theorem finish (s : St) : Run B.publish s B.halt (done s) :=
  .store (.store (.store (.store (.label .refl))))

/-- Publication cannot change an already emitted pair or the destination
word. The two fresh counts come from different loops. -/
theorem publish (image : Payload s code) (x : Started s t r) (y : Wrote t u ts) :
    Published (done u).mem ⟨code,r,ts⟩ := by
  have count := y.count.trans (x.count.trans image.count)
  have terms : u.regs R.terms = ts.length := by rw [y.terms,x.terms,Nat.zero_add]
  have out := x.out.trans image.out
  have size : u.regs R.out - 2097152 = (Frame.mk code r ts).words.length := by
    simp only [y.out,out,Frame.words,List.length_cons,List.length_append,terms_width]
    omega
  have fixed (i) (hi : 2097154 ≤ i) : (done u).mem i = u.mem i := by
    simp only [done,store,upd_apply]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  have head : (done u).mem 2097152 = code.length := by simp [done,store,count]
  have number : (done u).mem 2097153 = ts.length := by simp [done,store,terms]
  have status : (done u).mem 524286 = 0 := by simp [done,store]
  have len : (done u).mem 524287 = (Frame.mk code r ts).words.length := by simp [done,store,size]
  refine ⟨len,status,At_cons.mpr ⟨head,At_cons.mpr ⟨number,?_⟩⟩⟩
  refine At_frame (m := u.mem) ?_ (fun i lo _ => fixed i lo)
  change At u.mem 2097154 (r.val :: (Isa.assemble (code.map Op.instr) ++ ts.flatMap Term.words))
  rw [At_cons,At_append]
  have bound : 2097154 < t.regs R.out := by omega
  refine ⟨(y.keep _ bound).trans x.dst,?_,by rw [← out]; exact y.data⟩
  refine At_frame image.data ?_
  intro i lo hi
  exact (y.keep _ (by omega)).trans (x.keep _ (by omega) (by omega))

/-- All tests and writes from `destination` to `halt`. The suffix length
is tied to `tail`, computed from the two keyword positions on the left. -/
theorem body_run {dest : Token} {rhs : List Token}
    (image : Payload s code) (first : s.regs R.first = 1200000)
    (stop : s.regs R.tail = s.regs R.first + 10 + 2*rhs.length)
    (atDest : Located s.mem (s.regs R.first+6) dest)
    (rows : Rows s.mem (s.regs R.first+10) rhs) :
    (Rejected B.destination s ∧ ¬∃ r ts, Destination dest r ∧ Tail (rhs ++ [byWord,affineWord]) ts) ∨
    ∃ r ts t, Destination dest r ∧ Tail (rhs ++ [byWord,affineWord]) ts ∧
      Run B.destination s B.halt t ∧ Published t.mem ⟨code,r,ts⟩ := by
  rcases destination image.zero atDest with ⟨reject,bad⟩ | ⟨r,t,ok,path,x⟩
  · exact .inl ⟨reject,fun ⟨r,_,valid,_⟩ => bad ⟨r,valid⟩⟩
  have saved : Rows t.mem (t.regs R.tok) rhs := by
    rw [x.tok]; exact x.rows rhs (by omega) rows
  have last : t.regs R.tail = t.regs R.tok + 2*rhs.length := by rw [x.tail,x.tok,stop]
  have above : 2097155 ≤ t.regs R.out := by rw [x.out,image.out]; omega
  rcases term_run rhs x.zero saved last above with ⟨reject,bad⟩ | ⟨u,ts,run,grammar,y⟩
  · exact .inl ⟨path.reject reject,fun ⟨_,ts,_,h⟩ => bad ⟨ts,h⟩⟩
  · exact .inr ⟨r,ts,done u,ok,grammar,path.trans (run.trans (finish u)),publish image x y⟩

end FormLang.Stage2.AffineParserGuest
