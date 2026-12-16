import FormLang.Stage2.AffineParserGuestNumber
import FormLang.Stage2.AffineParserGuestTable

/-! Dispatch on the pointer pair itself. For both register prefixes the
minimum-length branch precedes the character reads. A token beginning with
`i` cannot fall back to a decimal literal on failure. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost SelfHost.Stage1

variable {s t : St} {w : Token}

private def Tests (p : Cursor) (s : St) (q : Cursor) (P : Prop) :=
  (Run p s q s ∧ P) ∨ (Run p s B.halt s ∧ ¬P)

namespace Tests
variable {p q : Cursor} {P : Prop} {x y : NamedScalar.Expr 16 true}

private theorem ne (rest : Tests p s q P) :
    Tests (.branch ⟨x,.ne,y⟩ Label.halt.bytes :: p) s q (x.eval s = y.eval s ∧ P) := by
  by_cases equal : x.eval s = y.eval s
  · have miss := decide_eq_false (show ¬ x.eval s ≠ y.eval s from fun h => h equal)
    rcases rest with ⟨r,ok⟩ | ⟨r,bad⟩
    · exact .inl ⟨.no miss r,equal,ok⟩
    · exact .inr ⟨.no miss r,fun h => bad h.2⟩
  · exact .inr ⟨.yes (decide_eq_true equal) .refl,fun h => equal h.1⟩

private theorem short (rest : Tests p s q P) :
    Tests (.branch ⟨x,.lt,y⟩ Label.halt.bytes :: p) s q (y.eval s ≤ x.eval s ∧ P) := by
  by_cases bad : x.eval s < y.eval s
  · exact .inr ⟨.yes (decide_eq_true bad) .refl,fun h => Nat.not_lt.mpr h.1 bad⟩
  · rcases rest with ⟨r,ok⟩ | ⟨r,no⟩
    · exact .inl ⟨.no (decide_eq_false bad) r,Nat.le_of_not_lt bad,ok⟩
    · exact .inr ⟨.no (decide_eq_false bad) r,fun h => no h.2⟩

private theorem done : Tests p s p True := .inl ⟨.refl,trivial⟩
end Tests

/-- The `out` token includes a nonempty, bounded register number. -/
def Destination (w : Token) (r : Reg) : Prop :=
  ∃ ds, w = 111 :: 117 :: 116 :: ds ∧ Number 2 ds r.val

private def outTest (s : St) :=
  s.regs R.p + 4 ≤ s.regs R.stop ∧ s.mem (s.regs R.p) = 111 ∧
  s.mem (s.regs R.p+1) = 117 ∧ s.mem (s.regs R.p+2) = 116 ∧ True

private theorem out_split (test : outTest s) (data : At s.mem (s.regs R.p) w)
    (stop : s.regs R.stop = s.regs R.p + w.length) :
    ∃ ds, w = 111 :: 117 :: 116 :: ds ∧ ds ≠ [] ∧ At s.mem (s.regs R.p+3) ds := by
  obtain ⟨len,a,b,c,_⟩ := test
  have bound : 4 ≤ w.length := by omega
  match w with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | x :: y :: z :: d :: ds =>
    obtain ⟨hx,hy,hz,rest⟩ := (show s.mem (s.regs R.p) = x ∧ s.mem (s.regs R.p+1) = y ∧
      s.mem (s.regs R.p+2) = z ∧ At s.mem (s.regs R.p+3) (d :: ds) by
        simpa only [At_cons] using data)
    exact ⟨d :: ds,by rw [← hx,← hy,← hz,a,b,c],by simp,rest⟩

private theorem out_run (zero : s.mem 524287 = 0) (data : At s.mem (s.regs R.p) w)
    (stop : s.regs R.stop = s.regs R.p + w.length) :
    (Rejected B.outToken s ∧ ¬∃ r, Destination w r) ∨
    ∃ r t, Destination w r ∧ Run B.outToken s B.destinationValue t ∧
      t.mem = s.mem ∧ t.regs R.val = r.val ∧ t.regs R.tok = s.regs R.tok ∧
      t.regs R.count = s.regs R.count ∧ t.regs R.out = s.regs R.out ∧ t.regs R.tail = s.regs R.tail := by
  have check : Tests B.outToken s B.outDigits (outTest s) := .short (.ne (.ne (.ne .done)))
  rcases check with ⟨prefixRun,pass⟩ | ⟨halt,bad⟩
  · obtain ⟨ds,rfl,ne,atDigits⟩ := out_split pass data stop
    let u := setReg (setReg s R.p (s.regs R.p+3)) R.kind 2
    have run : Run B.outToken s B.number u := prefixRun.trans (.assign (.assign (.jump .refl)))
    have endAt : u.regs R.stop = u.regs R.p + ds.length := by
      change s.regs R.stop = s.regs R.p + 3 + ds.length
      simp only [List.length_cons] at stop; omega
    rcases run_number_out ne atDigits endAt rfl zero with ⟨reject,none⟩ | ⟨r,t,read,path,keep,val⟩
    · refine .inl ⟨run.reject reject,?_⟩
      rintro ⟨r,ds',eq,num⟩
      simp only [List.cons.injEq,true_and] at eq
      subst ds'
      rw [(readReg_iff ..).mpr num] at none; contradiction
    · exact .inr ⟨r,t,⟨ds,rfl,(readReg_iff ..).mp read⟩,run.trans path,keep.mem,val,keep.tok,
        keep.count,keep.out,keep.tail⟩
  · refine .inl ⟨⟨s,halt,zero⟩,?_⟩
    rintro ⟨r,ds,rfl,num⟩
    have len := List.length_pos_iff.mpr num.nonempty
    simp only [At_cons] at data
    simp only [List.length_cons] at stop
    exact bad ⟨by omega,data.1,data.2.1,data.2.2.1,trivial⟩

structure Started (s t : St) (r : Reg) : Prop where
  zero : t.mem 524287 = 0
  dst : t.mem 2097154 = r.val
  keep : ∀ i, 524288 ≤ i → i ≠ 2097154 → t.mem i = s.mem i
  terms : t.regs R.terms = 0
  tok : t.regs R.tok = s.regs R.first + 10
  count : t.regs R.count = s.regs R.count
  out : t.regs R.out = s.regs R.out
  tail : t.regs R.tail = s.regs R.tail

theorem destination (zero : s.mem 524287 = 0) (row : Located s.mem (s.regs R.first + 6) w) :
    (Rejected B.destination s ∧ ¬∃ r, Destination w r) ∨
    ∃ r t, Destination w r ∧ Run B.destination s B.term t ∧ Started s t r := by
  let a := s.regs R.first+6
  let u := setReg (setReg (setReg s R.tok a) R.p (s.mem a)) R.stop (s.mem (a+1))
  have setup : Run B.destination s B.outToken u := .assign (.assign (.assign .refl))
  rcases out_run (s := u) zero row.data row.stop with ⟨bad,none⟩ | ⟨r,v,ok,path,mem,val,tok,count,out,tail⟩
  · exact .inl ⟨setup.reject bad,none⟩
  let t := setReg (setReg (store (store v 2097154 (v.regs R.val)) 524286 3) R.terms 0)
    R.tok (v.regs R.tok+4)
  have done : Run B.destinationValue v B.term t := .store (.store (.assign (.assign (.jump .refl))))
  have frame : t.mem = Isa.upd (Isa.upd s.mem 2097154 r.val) 524286 3 := by
    change Isa.upd (Isa.upd v.mem 2097154 (v.regs R.val)) 524286 3 = _
    rw [mem,val]; rfl
  refine .inr ⟨r,t,ok,setup.trans (path.trans done),?_,?_,?_,rfl,congrArg (·+4) tok,count,out,tail⟩
  · rw [frame]; exact zero
  · rw [frame]; rfl
  · intro i lo ne
    rw [frame,upd_apply,ite_eq_right (by omega),upd_apply,ite_eq_right ne]

structure Operand (s t : St) (a : Term) : Prop where
  mem : t.mem = s.mem
  tok : t.regs R.tok = s.regs R.tok
  tail : t.regs R.tail = s.regs R.tail
  terms : t.regs R.terms = s.regs R.terms
  count : t.regs R.count = s.regs R.count
  out : t.regs R.out = s.regs R.out
  words : [t.regs R.kind,t.regs R.val] = a.words

private theorem input_split (data : At s.mem (s.regs R.p) w)
    (stop : s.regs R.stop = s.regs R.p + w.length) (first : s.mem (s.regs R.p) = 105)
    (len : s.regs R.p+3 ≤ s.regs R.stop) (second : s.mem (s.regs R.p+1) = 110) :
    ∃ ds, w = 105 :: 110 :: ds ∧ ds ≠ [] ∧ At s.mem (s.regs R.p+2) ds := by
  have bound : 3 ≤ w.length := by omega
  match w with
  | [] | [_] | [_,_] => contradiction
  | x :: y :: d :: ds =>
    obtain ⟨hx,rest⟩ := At_cons.mp data
    obtain ⟨hy,tail⟩ := At_cons.mp rest
    exact ⟨d :: ds,by rw [← hx,← hy,first,second],by simp,tail⟩

private theorem input_run (zero : s.mem 524287 = 0) (data : At s.mem (s.regs R.p) w)
    (stop : s.regs R.stop = s.regs R.p + w.length) (first : s.mem (s.regs R.p) = 105) :
    (Rejected B.inputToken s ∧ ¬∃ a, Atom w a) ∨
    ∃ a t, Atom w a ∧ Run B.inputToken s B.emit t ∧ Operand s t a := by
  have check : Tests B.inputToken s B.inputDigits
      (s.regs R.p + 3 ≤ s.regs R.stop ∧ s.mem (s.regs R.p+1) = 110 ∧ True) := .short (.ne .done)
  rcases check with ⟨prefixRun,pass⟩ | ⟨halt,bad⟩
  · obtain ⟨ds,rfl,ne,atDigits⟩ := input_split data stop first pass.1 pass.2.1
    let u := setReg (setReg s R.kind 1) R.p (s.regs R.p+2)
    have run : Run B.inputToken s B.number u := prefixRun.trans (.assign (.assign (.label .refl)))
    have endAt : u.regs R.stop = u.regs R.p + ds.length := by
      change s.regs R.stop = s.regs R.p + 2 + ds.length
      simp only [List.length_cons] at stop; omega
    rcases run_number_input ne atDigits endAt rfl zero with ⟨reject,none⟩ | ⟨r,t,read,path,keep,val⟩
    · refine .inl ⟨run.reject reject,?_⟩
      rintro ⟨a,atom⟩
      have := (readAtom_iff ..).mpr atom
      rw [readAtom,none] at this; contradiction
    · exact .inr ⟨.input r,t,.input ((readReg_iff ..).mp read),run.trans path,
        keep.mem,keep.tok,keep.tail,keep.terms,keep.count,keep.out,by rw [keep.kind,val]; rfl⟩
  · refine .inl ⟨⟨s,halt,zero⟩,?_⟩
    rintro ⟨a,atom⟩
    cases atom with
    | input num =>
      have len := List.length_pos_iff.mpr num.nonempty
      simp only [At_cons] at data
      simp only [List.length_cons] at stop
      exact bad ⟨by omega,data.2.1,trivial⟩
    | lit num =>
      have lt := List.length_pos_iff.mpr num.nonempty
      have char : w[0] = 105 := (data 0 lt).symm.trans first
      have := num.digits _ (List.getElem_mem lt)
      omega

/-- A successful result is an actual ordered pair to be emitted. The
literal/input choice uses the byte under the first span pointer. -/
theorem operand (zero : s.mem 524287 = 0) (row : Located s.mem (s.regs R.tok) w) :
    (Rejected B.atom s ∧ ¬∃ a, Atom w a) ∨
    ∃ a t, Atom w a ∧ Run B.atom s B.emit t ∧ Operand s t a := by
  let a := s.regs R.tok
  let u := setReg (setReg (setReg s R.p (s.mem a)) R.stop (s.mem (a+1))) R.kind 0
  by_cases first : s.mem (s.mem a) = 105
  · have path : Run B.atom s B.inputToken u :=
      .assign (.assign (.assign (.no (decide_eq_false (fun h => h first)) .refl)))
    rcases input_run (s := u) zero row.data row.stop first with ⟨bad,none⟩ | ⟨v,t,ok,run,keep⟩
    · exact .inl ⟨path.reject bad,none⟩
    · exact .inr ⟨v,t,ok,path.trans run,keep.mem,keep.tok,keep.tail,keep.terms,
        keep.count,keep.out,keep.words⟩
  · have path : Run B.atom s B.number u :=
      .assign (.assign (.assign (.yes (decide_eq_true first) .refl)))
    rcases run_number_lit (s := u) row.ne row.data row.stop rfl zero with
      ⟨bad,none⟩ | ⟨v,t,read,run,keep,val⟩
    · refine .inl ⟨path.reject bad,?_⟩
      rintro ⟨term,atom⟩
      cases atom with
      | input => exact first (At_cons.mp row.data).1
      | lit num => rw [(readLit_iff ..).mpr num] at none; contradiction
    · exact .inr ⟨.lit v,t,.lit ((readLit_iff ..).mp read),path.trans run,
        keep.mem,keep.tok,keep.tail,keep.terms,keep.count,keep.out,by rw [keep.kind,val]; rfl⟩

end FormLang.Stage2.AffineParserGuest
