import FormLang.Stage2.AffineParserGuestTable

/-! `scan` through `separator`. A run stops at the first boundary,
including the transport NUL. Nonempty runs write one span, not a copy of
the word. No previous contents of either scratch cell are used. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource SelfHost SelfHost.Stage1

namespace Scan

structure Bounds (s : St) (n : Nat) : Prop where
  limit : s.regs R.p + n ≤ s.regs R.text + 131072
  low : 524289 ≤ s.regs R.p
  high : s.regs R.p + n < 1200000
  table : 1200000 ≤ s.regs R.tok
  room : s.regs R.tok + 2*n ≤ 2097152

structure Moved (s t : St) (n k : Nat) : Prop where
  text : t.regs R.text = s.regs R.text
  first : t.regs R.first = s.regs R.first
  count : t.regs R.count = s.regs R.count
  out : t.regs R.out = s.regs R.out
  ptr : t.regs R.p = s.regs R.p + n
  tok : t.regs R.tok = s.regs R.tok + 2*k

structure Scanned (s t : St) (n : Nat) (ws : List Token) : Prop extends Moved s t n ws.length where
  keep : ∀ i, i < s.regs R.tok ∨ t.regs R.tok ≤ i → t.mem i = s.mem i
  tracks : Tracks t.mem (s.regs R.p) n (s.regs R.tok) ws

variable {s t u : St} {n k a b c : Nat} {w : Token} {ws vs : List Token}

theorem Bounds.take (h : Bounds s n) (le : k ≤ n) : Bounds s k := by
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> omega

theorem Moved.trans (x : Moved s t n a) (y : Moved t u k b) : Moved s u (n+k) (a+b) :=
  ⟨y.text.trans x.text,y.first.trans x.first,y.count.trans x.count,y.out.trans x.out,
    by rw [y.ptr,x.ptr,Nat.add_assoc],by rw [y.tok,x.tok,Nat.mul_add,Nat.add_assoc]⟩

theorem Scanned.rest (x : Scanned s t n ws) (h : Bounds s (n+k)) : Bounds t k := by
  have := x.tracks.len
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> simp only [x.ptr,x.text,x.tok] <;> omega

theorem Scanned.input (x : Scanned s t n ws) (h : Bounds s n) {pos : Nat} {data : List Nat}
    (src : At s.mem pos data) (hi : pos + data.length ≤ 1200000) : At t.mem pos data :=
  At_frame src fun i _ lt => x.keep i (.inl (by have := h.table; omega))

theorem Scanned.append (x : Scanned s t n ws) (y : Scanned t u k vs) (h : Bounds s n) :
    Scanned s u (n+k) (ws ++ vs) := by
  obtain ⟨_,_,_,_,_⟩ := h
  have xt := x.tok
  have yt := y.tok
  refine ⟨by rw [List.length_append]; exact x.toMoved.trans y.toMoved,?_,?_⟩
  · intro i outside
    exact (y.keep i (by omega)).trans (x.keep i (by omega))
  · have tail := y.tracks
    rw [x.ptr,x.tok] at tail
    exact (x.tracks.frame (by omega) (fun i hi => y.keep i (.inl (by omega)))).append tail

/-- The only memory effect of either nonempty flush path. -/
def pair (s : St) (a b : Nat) :=
  Isa.upd (Isa.upd s.mem (s.regs R.tok) a) (s.regs R.tok+1) b

theorem written (h : Bounds s w.length) (data : At s.mem (s.regs R.p) w) (ne : w ≠ [])
    (shape : Plain w ∨ ∃ c, Mark c ∧ w = [c]) (x : Moved s t w.length 1)
    (mem : t.mem = pair s (s.regs R.p) (s.regs R.p+w.length)) : Scanned s t w.length [w] := by
  obtain ⟨_,low,high,table,room⟩ := h
  have pos := List.length_pos_iff.mpr ne
  have tok := x.tok
  have keep (i) (outside : i < s.regs R.tok ∨ t.regs R.tok ≤ i) : t.mem i = s.mem i := by
    rw [mem,pair,upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right (by omega)]
  have start : t.mem (s.regs R.tok) = s.regs R.p := by simp [mem,pair]
  refine ⟨x,keep,Tracks.one ⟨by omega,by omega,by omega,?_,?_,ne,shape⟩ start⟩
  · rw [start,mem,pair,upd_apply,ite_eq_left rfl]
  · rw [start]
    exact At_frame data fun i _ lt => keep i (.inl (by omega))

private def loaded (s : St) := setReg s R.ch (s.mem (s.regs R.p))

private theorem load (h : s.regs R.p ≤ s.regs R.text + 131072) :
    Run B.scan s B.classify (loaded s) :=
  .no (decide_eq_false (Nat.not_lt.mpr h)) (.assign .refl)

-- A chain of equality tests, all with the same positive edge.
private def Boundary (s : St) (q : Cursor) (P : Prop) := P → Run q s B.boundary s

private theorem Boundary.test {q : Cursor} {P : Prop} {v : Fin (2^64)}
    (h : Boundary s q P) : Boundary s
      (.branch ⟨.reg R.ch,.eq,.lit v⟩ Label.boundary.bytes :: q) (s.regs R.ch = v.val ∨ P) := by
  intro hit
  by_cases yes : s.regs R.ch = v.val
  · exact .yes (decide_eq_true yes) .refl
  · exact .no (decide_eq_false yes) (h (hit.resolve_left yes))

private theorem boundary (hit : s.regs R.ch = 0 ∨ Space (s.regs R.ch) ∨ Mark (s.regs R.ch)) :
    Run B.classify s B.boundary s := by
  have path : Boundary s B.classify
      (s.regs R.ch = 0 ∨ s.regs R.ch = 32 ∨ s.regs R.ch = 9 ∨ s.regs R.ch = 11 ∨
       s.regs R.ch = 12 ∨ s.regs R.ch = 58 ∨ s.regs R.ch = 61 ∨ s.regs R.ch = 43 ∨ False) :=
    .test (.test (.test (.test (.test (.test (.test (.test (fun h => h.elim))))))))
  exact path (by unfold Space Mark at hit; omega)

private theorem plain (nz : s.regs R.ch ≠ 0) (sp : ¬Space (s.regs R.ch))
    (punct : ¬Mark (s.regs R.ch)) : Run B.classify s B.scan (setReg s R.p (s.regs R.p+1)) := by
  obtain ⟨a,b,c,d⟩ : s.regs R.ch ≠ 32 ∧ s.regs R.ch ≠ 9 ∧ s.regs R.ch ≠ 11 ∧
      s.regs R.ch ≠ 12 := by unfold Space at sp; omega
  obtain ⟨e,f,g⟩ : s.regs R.ch ≠ 58 ∧ s.regs R.ch ≠ 61 ∧ s.regs R.ch ≠ 43 := by
    unfold Mark at punct; omega
  exact .no (decide_eq_false nz) (.no (decide_eq_false a) (.no (decide_eq_false b)
    (.no (decide_eq_false c) (.no (decide_eq_false d) (.no (decide_eq_false e)
    (.no (decide_eq_false f) (.no (decide_eq_false g) (.assign (.jump .refl)))))))))

/-- The entire plain run, not just a bound on a number of iterations. -/
private theorem read (ok : Plain w) (nz : 0 ∉ w) (hit : c = 0 ∨ Space c ∨ Mark c)
    (limit : s.regs R.p + w.length ≤ s.regs R.text + 131072)
    (data : At s.mem (s.regs R.p) w) (last : s.mem (s.regs R.p+w.length) = c) :
    ∃ t, Run B.scan s B.boundary t ∧ Moved s t w.length 0 ∧ t.mem = s.mem ∧
      t.regs R.start = s.regs R.start ∧ t.regs R.ch = c := by
  induction w generalizing s with
  | nil =>
    have ch : (loaded s).regs R.ch = c := last
    exact ⟨_,(load limit).trans (boundary (by rw [ch]; exact hit)),
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,ch⟩
  | cons b w ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    have ch : (loaded s).regs R.ch = b := head
    obtain ⟨sp,mark⟩ := ok b (.head _)
    have next := plain (s := loaded s) (by rw [ch]; exact fun e => nz (e ▸ .head _))
      (by rw [ch];exact sp) (by rw [ch];exact mark)
    let u := setReg (loaded s) R.p (s.regs R.p+1)
    have step : Moved s u 1 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [List.length_cons] at limit last
    obtain ⟨t,path,moved,mem,start,ch'⟩ := ih (s := u) (fun _ inside => ok _ (.tail _ inside))
      (fun inside => nz (.tail _ inside)) (by rw [step.ptr,step.text]; omega) tail
      (by change s.mem (s.regs R.p+1+w.length) = c; rw [show s.regs R.p+1+w.length =
        s.regs R.p+(w.length+1) by omega]; exact last)
    exact ⟨t,(load (by omega)).trans (next.trans path),
      by rw [List.length_cons,Nat.add_comm w.length 1]; exact step.trans moved,mem,start,ch'⟩

theorem flush (h : Bounds s w.length) (beginning : s.regs R.start = s.regs R.p)
    (ok : Plain w) (nz : 0 ∉ w) (hit : c = 0 ∨ Space c ∨ Mark c)
    (data : At s.mem (s.regs R.p) w) (last : s.mem (s.regs R.p+w.length) = c) :
    ∃ t, Run B.scan s B.separator t ∧ Scanned s t w.length (piece w) ∧ t.regs R.ch = c := by
  obtain ⟨t,path,moved,mem,start,ch⟩ := read ok nz hit h.limit data last
  have base := start.trans beginning
  by_cases empty : w = []
  · subst w
    have eq : t.regs R.start = t.regs R.p := base.trans moved.ptr.symm
    exact ⟨t,path.trans (.yes (decide_eq_true eq) .refl),⟨moved,fun _ _ => congrFun mem _,.empty⟩,ch⟩
  · have diff : t.regs R.start ≠ t.regs R.p := by
      rw [base,moved.ptr]; have := List.length_pos_iff.mpr empty; omega
    let u := setReg {t with mem := pair t (t.regs R.start) (t.regs R.p)} R.tok (t.regs R.tok+2)
    have step : Run B.boundary t B.separator u :=
      .no (decide_eq_false diff) (.store (.store (.assign (.label .refl))))
    have more : Moved t u 0 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [piece,ite_eq_right empty]
    refine ⟨u,path.trans step,written h data empty (.inl ok) (moved.trans more) ?_,ch⟩
    change pair t _ _ = _
    unfold pair
    rw [moved.ptr,base,moved.tok,mem,Nat.mul_zero,Nat.add_zero]

end Scan
end FormLang.Stage2.AffineParserGuest
