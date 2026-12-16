import FormLang.Stage2.AffineParserGuestTokens
import FormLang.Stage2.AffineParserGuestKeywords
import FormLang.Stage2.AffineParserGuestPublish

/-! From staged bytes to the whole-token declaration grammar. The last
two token positions are selected by length alone, before either keyword
has been checked. Any rejection rules out all possible declarations. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost SelfHost.Stage1

variable {s : St} {code : List Op} {kw name colon dest eq bw aw : Token} {rhs ws : List Token}
  {r : Reg} {ts : List Term}

private theorem split_tokens (len : 8 ≤ ws.length) :
    ∃ kw name colon dest eq rhs bw aw, ws = kw :: name :: colon :: dest :: eq :: (rhs ++ [bw,aw]) := by
  match ws with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => contradiction
  | kw :: name :: colon :: dest :: eq :: tail =>
    simp only [List.length_cons] at len
    have two : (tail.drop (tail.length-2)).length = 2 := by rw [List.length_drop]; omega
    have pair {xs : List Token} (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
      match xs with
      | [x,y] => exact ⟨x,y,rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp only [List.length_cons,List.length_nil] at h; omega
    obtain ⟨bw,aw,rest⟩ := pair two
    exact ⟨kw,name,colon,dest,eq,tail.take (tail.length-2),bw,aw,
      by rw [← rest,List.take_append_drop]⟩

private theorem ends (h : Tail ws ts) : ∃ words, ws = words ++ [byWord,affineWord] := by
  induction h with
  | @last w _ _ => exact ⟨[w],rfl⟩
  | @plus w _ _ _ _ _ ih =>
    obtain ⟨words,rfl⟩ := ih
    exact ⟨w :: [43] :: words,rfl⟩

private theorem declaration_iff :
    Declaration (kw :: name :: colon :: dest :: eq :: (rhs ++ [bw,aw])) r ts ↔
    Keywords kw name colon eq bw aw ∧ Destination dest r ∧ Tail (rhs ++ [byWord,affineWord]) ts := by
  constructor
  · intro h
    cases h with
    | intro valid num tail =>
      obtain ⟨_,same⟩ := ends tail
      have suffix := List.append_inj_right' same rfl
      simp only [List.cons.injEq,and_true] at suffix
      obtain ⟨rfl,rfl⟩ := suffix
      exact ⟨⟨rfl,valid,rfl,rfl,rfl,rfl⟩,⟨_,rfl,num⟩,tail⟩
  · rintro ⟨⟨rfl,valid,rfl,rfl,rfl,rfl⟩,⟨ds,rfl,num⟩,tail⟩
    exact .intro valid num tail

/-- The shape of the token list is derived from the count gate. No token
contents are required in the invocation contract. -/
theorem declaration_run (image : Payload s code) (len : 8 ≤ ws.length)
    (rows : Rows s.mem (s.regs R.first) ws) (first : s.regs R.first = 1200000)
    (front : s.mem (s.regs R.first) = s.regs R.text)
    (stop : s.regs R.tok = s.regs R.first + 2*ws.length) :
    (Rejected B.theoremToken s ∧ ¬∃ r ts, Declaration ws r ts) ∨
    ∃ r ts t, Declaration ws r ts ∧ Run B.theoremToken s B.halt t ∧ Published t.mem ⟨code,r,ts⟩ := by
  obtain ⟨kw,name,colon,dest,eq,rhs,bw,aw,rfl⟩ := split_tokens len
  simp only [List.length_append,List.length_cons,List.length_nil] at stop
  rcases keyword_run image.zero rows front (by omega) with
    ⟨reject,bad⟩ | ⟨keys,t,path,mem,base,count,out,tail⟩
  · exact .inl ⟨reject,fun ⟨_,_,decl⟩ => bad (declaration_iff.mp decl).1⟩
  have saved : Payload t code := ⟨by rw [mem,image.zero],by rw [mem]; exact image.data,
    count.trans image.count,out.trans image.out⟩
  have dst : Located t.mem (t.regs R.first+6) dest := by rw [mem,base]; exact rows.2.2.2.1
  have rest : Rows t.mem (t.regs R.first+10) rhs := by
    rw [mem,base]; exact (Rows.append.mp rows.2.2.2.2.2).1
  rcases body_run saved (base.trans first) (by rw [base,tail]) dst rest with
    ⟨reject,bad⟩ | ⟨r,ts,u,num,terms,finish,words⟩
  · exact .inl ⟨path.reject reject,fun ⟨r,ts,decl⟩ => bad ⟨r,ts,(declaration_iff.mp decl).2⟩⟩
  · exact .inr ⟨r,ts,u,declaration_iff.mpr ⟨keys,num,terms⟩,path.trans finish,words⟩

/-- Read the exact staged suffix, including the transport terminator, and
compose all token checks through the published frame or a rejected run. -/
theorem text_run {text : List Nat} (image : Payload s code) (size : text.length ≤ 131072)
    (ascii : ∀ c ∈ text, 0 < c ∧ c < 128) (ptr : s.regs R.p = s.regs R.text)
    (start : s.regs R.start = s.regs R.text) (first : s.regs R.first = 1200000)
    (tok : s.regs R.tok = 1200000) (lo : 524289 ≤ s.regs R.text) (hi : s.regs R.text ≤ 1048577)
    (data : At s.mem (s.regs R.text) (text ++ [0])) :
    (Rejected B.scan s ∧ ¬∃ r ts, Equation text r ts) ∨
    ∃ r ts t, Equation text r ts ∧ Run B.scan s B.halt t ∧ Published t.mem ⟨code,r,ts⟩ := by
  have bound : Scan.Bounds s text.length := by constructor <;> omega
  have nz : 0 ∉ text := fun h => Nat.lt_irrefl _ (ascii 0 h).1
  rw [← ptr] at data
  obtain ⟨t,scan,x⟩ := Scan.run bound (start.trans ptr.symm) nz data
  have beginAt : s.regs R.p = t.regs R.text := ptr.trans x.text.symm
  have firstAt := x.first.trans first
  have table : s.regs R.tok = t.regs R.first := tok.trans firstAt.symm
  have tr := x.tracks
  rw [beginAt,table] at tr
  have endTok := x.tok
  rw [table] at endTok
  have stop := x.ptr
  rw [beginAt] at stop
  have raw := x.input bound (At_append.mp data).1 (Nat.le_of_lt bound.high)
  rw [beginAt] at raw
  have zero := (x.keep 524287 (.inl (by omega))).trans image.zero
  rcases edges size ascii zero tr raw stop endTok with ⟨reject,bad⟩ | ⟨path,len,line⟩
  · exact .inl ⟨scan.reject reject,bad⟩
  have saved : Payload t code := by
    refine ⟨zero,At_frame image.data ?_,x.count.trans image.count,x.out.trans image.out⟩
    have := tr.len
    intro i lower _
    exact x.keep i (.inr (by omega))
  have front := (tr.trim raw (by omega)).mpr ⟨line.first,line.last⟩
  rcases declaration_run saved len tr.rows firstAt front.1 endTok with
    ⟨reject,bad⟩ | ⟨r,ts,u,decl,run,words⟩
  · refine .inl ⟨(scan.trans path).reject reject,?_⟩
    rintro ⟨r,ts,_,ws,tokenized,decl⟩
    exact bad ⟨r,ts,by rw [(tokenize_iff ..).mpr tokenized]; exact decl⟩
  · exact .inr ⟨r,ts,u,⟨line,_,(tokenize_iff ..).mp rfl,decl⟩,scan.trans (path.trans run),words⟩

end FormLang.Stage2.AffineParserGuest
