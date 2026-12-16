import FormLang.Stage2.TermParserGuestSnapshotBits

/-!
# Copying the three counted spans of the slot 10 packet

All malformed-size and out-of-range edges lead to `invalid` with status
still set. A successful trace must therefore have complete image rows,
nonzero source bytes and 32-bit payload cells. The bounds on the unread
packet keep it disjoint from every output store.
-/
namespace FormLang.Stage2.TermParserGuest.Snap
open SelfHost SelfHost.Stage1 TermQuote

variable {s t u : St} {p q : Cursor} {xs ys : List Nat}
  {x y : NamedScalar.Expr 23 true} {cnt off dst : Nat}

private theorem upper (ok : Success (.branch ⟨x,.gt,y⟩ Label.invalid.bytes :: p) s u)
    (status : s.mem 524286 ≠ 0) : x.eval s ≤ y.eval s ∧ Success p s u := by
  by_cases bad : x.eval s > y.eval s
  · exact ((ok.after (q := B.invalid) (.yes (decide_eq_true bad) .refl)).invalid status).elim
  exact ⟨Nat.le_of_not_gt bad,ok.after (.no (decide_eq_false bad) .refl)⟩

theorem checked (ok : Success (.branch ⟨x,.eq,.lit 0⟩ Label.invalid.bytes ::
    .branch ⟨x,.gt,y⟩ Label.invalid.bytes :: p) s u) (status : s.mem 524286 ≠ 0) :
    0 < x.eval s ∧ x.eval s ≤ y.eval s ∧ Success p s u := by
  by_cases zero : x.eval s = 0
  · exact ((ok.after (q := B.invalid) (.yes (decide_eq_true zero) .refl)).invalid status).elim
  exact ⟨Nat.pos_of_ne_zero zero,upper (ok.after (.no (decide_eq_false zero) .refl)) status⟩

/-- The unread part of `copy_image` or `copy_source`. The image cursor
still points at the NUL, while the source cursor points at its count. -/
structure Reading (s : St) (off cnt : Nat) (xs : List Nat) : Prop where
  status : s.mem 524286 ≠ 0
  count : s.mem cnt = s.regs R.tmp + xs.length
  room : s.regs R.pc + off + s.regs R.tmp + xs.length ≤ 8000000
  data : At s.mem (s.regs R.pc + off + s.regs R.tmp) xs

structure Part (s t : St) (dst : Nat) (xs : List Nat) : Prop extends
    Block s t (dst + s.regs R.tmp) xs where
  pc : t.regs R.pc = s.regs R.pc
  tmp : t.regs R.tmp = s.regs R.tmp + xs.length

private theorem Part.append (a : Part s t dst xs) (b : Part t u dst ys) :
    Part s u dst (xs ++ ys) := by
  have block := b.toBlock
  rw [a.tmp,← Nat.add_assoc] at block
  exact ⟨a.toBlock.append block,b.pc.trans a.pc,by rw [b.tmp,a.tmp,List.length_append,Nat.add_assoc]⟩

private theorem Reading.rest (r : Reading s off cnt (xs ++ ys)) (a : Part s t dst xs)
    (lo : 8000000 ≤ dst) (small : cnt < 8000000) : Reading t off cnt ys := by
  have room := r.room
  rw [List.length_append] at room
  refine ⟨?_,?_,?_,?_⟩
  · rw [a.frame _ (by omega)]; exact r.status
  · rw [a.frame _ (by omega),r.count,a.tmp,List.length_append,Nat.add_assoc]
  · rw [a.pc,a.tmp]; omega
  · rw [a.pc,a.tmp,← Nat.add_assoc]
    exact At_frame (At_append.mp r.data).2 fun k _ hi => a.frame k (by omega)

private theorem put {k v : Nat} (addr : x.eval s = k) (val : y.eval s = v)
    (tail : Run p (store s k v) q t) : Run (.scalar (.store x y) :: p) s q t := by
  subst k v
  exact .store tail

private theorem readEarlier {a j v : Nat} (ws : List Nat) (eq : j = a) (lo : a < 8000000)
    (read : s.mem a = v) :
    ProofDriver.write s.mem (8000000 + s.regs R.tmp) ws j = v := by
  rw [eq,ProofDriver.write_out (.inl (by omega)),read]

private theorem imageRow {a b c d : Nat}
    (data : At s.mem (s.regs R.pc + 2 + s.regs R.tmp) [a,b,c,d])
    (room : s.regs R.pc + 2 + s.regs R.tmp + 4 ≤ 8000000) :
    ∃ t, Run (B.copy_image.drop 1) s (B.copy_image.drop 6) t ∧ Part s t 8000000 [a,b,c,d] := by
  let k := 8000000 + s.regs R.tmp
  let t := setReg {s with mem := ProofDriver.write s.mem k [a,b,c,d]} R.tmp (s.regs R.tmp+4)
  refine ⟨t,?_,⟨⟨rfl,rfl,fun _ lt => ProofDriver.write_out (.inl lt),ProofDriver.write_at⟩,rfl,rfl⟩⟩
  simp only [At_cons] at data
  obtain ⟨a0,a1,a2,a3,_⟩ := data
  have h1 := readEarlier [a] (j := s.regs R.pc + 3 + s.regs R.tmp) (by omega) (by omega) a1
  have h2 := readEarlier [a,b] (j := s.regs R.pc + 4 + s.regs R.tmp) (by omega) (by omega) a2
  have h3 := readEarlier [a,b,c] (j := s.regs R.pc + 5 + s.regs R.tmp) (by omega) (by omega) a3
  have d1 : 8000001 + s.regs R.tmp = k + 1 := by omega
  have d2 : 8000002 + s.regs R.tmp = k + 2 := by omega
  have d3 : 8000003 + s.regs R.tmp = k + 3 := by omega
  exact put rfl a0 (put d1 h1 (put d2 h2 (put d3 h3 (.assign .refl))))

/-- In particular success is impossible for a final partial image row. -/
theorem copyImage {s : St} {xs : List Nat} (ok : Success B.copy_image s u) (r : Reading s 2 4999 xs) :
    ∃ t, Success (B.copy_image.drop 7) t u ∧ Part s t 8000000 xs ∧ xs.length % 4 = 0 := by
  obtain ⟨guard,ok⟩ := upper ok r.status
  have enough : 4 ≤ xs.length := by
    change s.regs R.tmp + 4 ≤ s.mem 4999 at guard
    rw [r.count] at guard
    omega
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => simp at enough
  | a :: b :: c :: d :: ys =>
    have r : Reading s 2 4999 ([a,b,c,d] ++ ys) := r
    have room := r.room
    rw [List.length_append] at room
    change s.regs R.pc + 2 + s.regs R.tmp + (4 + ys.length) ≤ 8000000 at room
    obtain ⟨t,run,part⟩ := imageRow (At_append.mp r.data).1 (by omega)
    have tail := r.rest part (by decide) (by decide)
    have next := ok.after run
    by_cases nil : ys = []
    · subst ys
      have stop : ¬ t.regs R.tmp < t.mem 4999 := by rw [tail.count]; exact Nat.lt_irrefl _
      exact ⟨t,next.after (.no (decide_eq_false stop) .refl),part,by simp⟩
    · have more : t.regs R.tmp < t.mem 4999 := by
        rw [tail.count]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr nil)
      obtain ⟨v,done,rest,whole⟩ := copyImage (next.after (.yes (decide_eq_true more) .refl)) tail
      exact ⟨v,done,part.append rest,by simp only [List.length_cons]; omega⟩

private theorem sourceByte {b : Nat} (ok : Success B.copy_source s u) (status : s.mem 524286 ≠ 0)
    (read : s.mem (s.regs R.pc + 1 + s.regs R.tmp) = b) :
    ∃ t, Success (B.copy_source.drop 5) t u ∧ Part s t 8600000 [b] ∧ 0 < b ∧ b ≤ 255 := by
  let a := setReg s R.ch (s.mem (s.regs R.pc + 1 + s.regs R.tmp))
  obtain ⟨lo,hi,ok⟩ := checked (ok.after (t := a) (.assign .refl)) status
  let t := setReg (store a (8600000 + s.regs R.tmp) b) R.tmp (s.regs R.tmp+1)
  refine ⟨t,ok.after (put rfl read (.assign .refl)),
    ⟨⟨rfl,rfl,fun _ lt => ite_eq_right (Nat.ne_of_lt lt),?_⟩,rfl,rfl⟩,?_,?_⟩
  · exact At_cons.mpr ⟨ite_eq_left rfl,At_nil _ _⟩
  · rw [← read]; exact lo
  · rw [← read]; exact hi

theorem copySource (ok : Success B.copy_source s u) (r : Reading s 1 4998 xs)
    (pos : 0 < xs.length) :
    ∃ t, Success (B.copy_source.drop 6) t u ∧ Part s t 8600000 xs ∧
      ∀ b ∈ xs, 0 < b ∧ b ≤ 255 := by
  induction xs generalizing s with
  | nil => cases pos
  | cons b ys ih =>
    obtain ⟨t,next,part,lo,hi⟩ := sourceByte ok r.status (At_cons.mp r.data).1
    have tail := Reading.rest (xs := [b]) (ys := ys) r part (by decide) (by decide)
    by_cases nil : ys = []
    · subst ys
      have stop : ¬ t.regs R.tmp < t.mem 4998 := by rw [tail.count]; exact Nat.lt_irrefl _
      exact ⟨t,next.after (.no (decide_eq_false stop) .refl),part,by simpa using And.intro lo hi⟩
    · have len := List.length_pos_iff.mpr nil
      have more : t.regs R.tmp < t.mem 4998 := by rw [tail.count]; exact Nat.lt_add_of_pos_right len
      obtain ⟨v,done,rest,valid⟩ := ih (next.after (.yes (decide_eq_true more) .refl)) tail len
      exact ⟨v,done,part.append rest,List.forall_mem_cons.mpr ⟨⟨lo,hi⟩,valid⟩⟩

private theorem cell {w : Nat} (ok : Success B.unpack s u) (status : s.mem 524286 ≠ 0)
    (read : s.mem (s.regs R.pc+1) = w) :
    ∃ t, Success (B.next_bit.drop 6) t u ∧ Block s t (s.regs R.base) (unpackWord w) ∧
      t.regs R.pc = s.regs R.pc + 1 ∧ t.regs R.start = s.regs R.start ∧
      t.regs R.base = s.regs R.base + 4 ∧ w < 2^32 := by
  let a := setReg (setReg s R.pc (s.regs R.pc+1)) R.val (s.mem (s.regs R.pc+1))
  obtain ⟨hi,ok⟩ := upper (ok.after (t := a) (.assign (.assign .refl))) status
  change s.mem (s.regs R.pc+1) ≤ 4294967295 at hi
  let b := setReg a R.slot (s.regs R.base+4)
  have fit : b.regs R.val < 2^32 := by change s.mem (s.regs R.pc+1) < 2^32; omega
  obtain ⟨t,run,block,pc,st,base⟩ := word fit rfl
  let v := setReg t R.base (t.regs R.base+4)
  have start : Success B.octet b u := ok.after (.assign (.label .refl))
  subst w
  exact ⟨v,start.after (run.trans (.assign .refl)),
    ⟨block.globals,block.budget,block.frame,block.data⟩,pc,st,congrArg (· + 4) base,fit⟩

/-- Every payload word is checked before decoding. No octets are trimmed,
including zero bytes in the last word. Stop at the payload length store. -/
theorem unpack (ok : Success B.unpack s u) (status : s.mem 524286 ≠ 0)
    (low : 8800000 ≤ s.regs R.base) (endpos : s.regs R.start = s.regs R.pc + xs.length)
    (room : s.regs R.start ≤ 8000000) (data : At s.mem (s.regs R.pc+1) xs) (pos : 0 < xs.length) :
    ∃ t, Success (B.next_bit.drop 7) t u ∧ Block s t (s.regs R.base) (xs.flatMap unpackWord) ∧
      t.regs R.base = s.regs R.base + 4 * xs.length ∧ ∀ w ∈ xs, w < 2^32 := by
  induction xs generalizing s with
  | nil => cases pos
  | cons w ys ih =>
    obtain ⟨read,rest⟩ := At_cons.mp data
    obtain ⟨t,next,block,pc,st,base,fit⟩ := cell ok status read
    rw [List.length_cons] at endpos
    rw [List.flatMap_cons,List.length_cons]
    by_cases nil : ys = []
    · subst ys
      have stop : ¬ t.regs R.pc < t.regs R.start := by rw [st,pc,endpos]; exact Nat.lt_irrefl _
      rw [List.flatMap_nil,List.append_nil]
      exact ⟨t,next.after (.no (decide_eq_false stop) .refl),block,base,by simpa using fit⟩
    · have len := List.length_pos_iff.mpr nil
      have more : t.regs R.pc < t.regs R.start := by omega
      have status' : t.mem 524286 ≠ 0 := by rw [block.frame _ (by omega)]; exact status
      have data' : At t.mem (t.regs R.pc+1) ys := by
        rw [pc]
        exact At_frame rest fun k _ hi => block.frame k (by omega)
      obtain ⟨v,done,out,fin,valid⟩ := ih (next.after (.yes (decide_eq_true more) .refl))
        status' (by omega) (by omega) (by omega) data' len
      have size : (unpackWord w).length = 4 := by rw [unpackWord_eq fit]; rfl
      rw [base,← size] at out
      exact ⟨v,done,block.append out,by omega,List.forall_mem_cons.mpr ⟨fit,valid⟩⟩

end FormLang.Stage2.TermParserGuest.Snap
