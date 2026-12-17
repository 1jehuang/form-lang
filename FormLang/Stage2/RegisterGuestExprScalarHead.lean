import FormLang.Stage2.RegisterGuestLine

/-! Recognizing the scalar arms of `dispatch` and `address` directly
from a gap-marked `Form`. Only declarations rule out a keyword or vector
home. In particular the spelling `vectors` is not reserved here. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Cmd Form MarkedRow erase)
open NamedParse (Names Row Token expression)
open NamedScalar (Expr Line)

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {m : Nat → Nat} {p : Nat}

/-- Dispatch has already consumed the declaration-order destination, not `=`. -/
def assignStart (s : St) (r : Nat) : St :=
  setReg (setReg (setReg s R.target r) R.mode 0) R.p (s.regs R.p + 3)

namespace ScalarExec

private theorem uncons {tok : Token} {xs : Row} (spell : erase ts = tok :: xs) :
    ∃ g us, ts = (tok,g) :: us ∧ erase us = xs := by
  cases ts with
  | nil => contradiction
  | cons pair ts =>
    obtain ⟨t,g⟩ := pair
    obtain ⟨rfl,tail⟩ := List.cons.inj spell
    exact ⟨g,ts,rfl,tail⟩

theorem assign_shape (dst : Fin ns.length) (e : Expr ns.length true)
    (form : Form ns ts (.scalar (.assign dst e))) :
    ∃ g xs, ts = (.name (ns.get dst),false) :: (.sym 61,g) :: xs ∧ erase xs = expression ns e := by
  obtain ⟨gap,spell⟩ := form
  rw [NamedParse.statement_assign] at spell
  obtain ⟨h,us,rfl,rest⟩ := uncons spell
  obtain ⟨g,xs,rfl,body⟩ := uncons rest
  change h = false at gap
  exact ⟨g,xs,by rw [gap],body⟩

theorem store_shape (addr val : Expr ns.length true) (form : Form ns ts (.scalar (.store addr val))) :
    ∃ xs ys g h, ts = (.sym 91,false) :: (xs ++ (.sym 93,g) :: (.sym 61,h) :: ys) ∧
      erase xs = expression ns addr ∧ erase ys = expression ns val := by
  obtain ⟨gap,spell⟩ := form
  rw [NamedParse.statement_store] at spell
  obtain ⟨mark,body,rfl,rest⟩ := uncons spell
  obtain ⟨xs,us,rfl,left,right⟩ := List.map_eq_append_iff.mp rest
  obtain ⟨g,tail,rfl,more⟩ := uncons right
  obtain ⟨h,ys,rfl,value⟩ := uncons more
  change mark = false at gap
  exact ⟨xs,ys,g,h,by rw [gap],left,value⟩

/-- A scalar RHS cannot take the vector-store edge. This also covers
nested loads and expressions beginning with a literal or a register. -/
theorem source_scalar (val : Expr ns.length true) (sym : Symbols d ns vs m)
    (tape : Tape d m p (ts ++ [lf])) (spell : erase ts = expression ns val) :
    m p < 2000000 ∨ m (m p + 3) < 33 := by
  cases ts with
  | nil =>
    have h : m p = 10 := tape.1.code
    left; omega
  | cons t ts =>
    have mem : t.1 ∈ expression ns val := by rw [← spell]; exact .head _
    have tok := NamedParse.expression_tokens ns val _ mem
    rw [tape.1.code]
    cases eq : t.1 with
    | lit => left; exact (by decide : 1 < 2000000)
    | sym c =>
      rw [eq] at tok
      simp only [NamedParse.ExprToken] at tok
      left; change c < 2000000; omega
    | name x =>
      rw [eq] at tok
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ ns from tok)
      right; change m (d (ns.get i) + 3) < 33
      rw [sym.scalar]
      have := sym.table.2.1
      omega
    | eol => left; exact (by decide : 10 < 2000000)

end ScalarExec

/-- Store dispatch depends only on the first cell and its gap. -/
theorem scalar_head (addr val : Expr ns.length true) (_sym : Symbols d ns vs m) (_keys : Keys d m)
    (tape : Tape d m p (ts ++ [lf])) (form : Form ns ts (.scalar (.store addr val))) :
    m p = 91 ∧ m (p+1) = 0 := by
  obtain ⟨_,_,_,_,rfl,_⟩ := ScalarExec.store_shape addr val form
  exact ⟨tape.1.code,tape.1.gap⟩

theorem assign_head (dst : Fin ns.length) (e : Expr ns.length true) (sym : Symbols d ns vs m)
    (keys : Keys d m) (tape : Tape d m p (ts ++ [lf])) (form : Form ns ts (.scalar (.assign dst e))) :
    2000000 ≤ m p ∧ m (p+1) = 0 ∧ m (p+3) ≠ 58 ∧ m p ≠ m 1500006 ∧ m p ≠ m 1500003 ∧
      m (m p + 3) = dst.val + 1 := by
  obtain ⟨_,_,rfl,_⟩ := ScalarExec.assign_shape dst e form
  obtain ⟨name,hit⟩ := tape.1.name
  have eq : m (p+3) = 61 := tape.2.1.code
  have allowed := sym.table.2.2 _ (List.get_mem ns dst)
  rw [name,keys.gotoKey,keys.ifKey]
  exact ⟨(sym.bounds _ hit).1,tape.1.gap,by omega,
    fun h => allowed.2.2.2 ((sym.name_eq hit).mp h),
    fun h => allowed.2.2.1 ((sym.name_eq hit).mp h),sym.scalar dst⟩

end FormLang.Stage2.RegisterGuest
