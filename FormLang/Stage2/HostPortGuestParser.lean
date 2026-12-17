import FormLang.Stage2.HostPortGuestSync
import FormLang.Stage2.TermParserGuestCheck

/-!
# The shift-tolerant slot 10 monitor is invariant under relocation

A conditional's length depends on the *named* comparison, which can
inspect memory. Do not assume the same answer for arbitrary mathematical
loads. Instead run its ordinary operand records, which fit inside either
branch length. The fetched test bounds both source homes, so their final
values agree even when the original expressions contain indirect loads.
The exempt key and reflection shifts may still wrap.
-/
namespace FormLang.Stage2.HostPort.Replay
open Artifact (Bytes)
open LinuxExec
open LinuxSeed (address imageBase verify supported)
open NamedControl hiding rows
open Isa (CodeAt Instr Basic MSt)
open TermParserGuest (Clean Safe Cursor program rows)
open TermParserGuest.B (entry)

variable {bs : Bytes} {w u : Window} {initial x y z b : State} {s t : MSt}
  {id start n m : Nat} {code : List Instr} {pc : Int}

private theorem fits {op : Basic} (f : Isa.fetch code pc = some (.basic op))
    (clean : Clean code pc s (n+1)) : effect s (.basic op) = Isa.execB op s := by
  cases op with
  | add =>
    have ok := clean .refl (Nat.zero_lt_succ _) f
    simp only [effect,AffineGuest.act,AffineGuest.plus,Nat.mod_eq_of_lt ok,Isa.execB]
  | _ => rfl

private theorem Sync.basic {ops : List Basic} (h : Sync bs w initial z start pc s t)
    (g : Guest bs id start code) (placed : CodeAt code pc (ops.map Instr.basic))
    (clear : Clean code pc t ops.length) :
    ∃ j, Sync bs w initial z start j (NamedScalar.run ops s) (NamedScalar.run ops t) := by
  induction ops generalizing pc s t with
  | nil => exact ⟨pc,h⟩
  | cons op ops ih =>
    change CodeAt code pc ([.basic op] ++ ops.map Instr.basic) at placed
    have f := placed.left.one
    have pair := (h.step g f).2
    have tail : Clean code (pc+1) (effect t (.basic op)) ops.length :=
      fun _ _ _ _ _ _ path bound => clear (.step f path) (Nat.succ_lt_succ bound)
    have eq := fits f clear
    rw [fits f (h.clean g clear),eq] at pair
    rw [eq] at tail
    exact ih pair placed.right tail

/-- The store expansion uses the very same two operand expansions,
followed by a single store. Recover their length from its width. -/
private theorem operand_bound {k : Nat} (a : Test k) (hit : Bool) :
    a.operands.length ≤ (a.cost hit).get .instr := by
  have size := scalar_width (.store a.lhs a.rhs)
  simp only [Cmd.width,Cmd.fixed,Cmd.uses,Option.isSome_none,Bool.false_eq_true,ite_false,
    Nat.add_zero,List.length_map,NamedScalar.Line.expand,NamedScalar.Line.cost,
    List.length_append,List.length_singleton,Cost.add_get] at size
  have len : a.operands.length + 1 = (a.lhs.cost + a.rhs.cost).get .instr + 1 := by
    rw [Test.operands,List.length_append]; exact size
  rw [Test.cost,Test.computeCost,Cost.add_get,Cost.add_get]
  omega

/-- Evaluate the branch operands with the checked ordinary records.
This avoids any agreement requirement on unmapped words. -/
private theorem Sync.test {k : Nat} {a : Test k} {hit : Bool}
    (h : Sync bs w initial z start pc s t) (g : Guest bs id start code)
    (placed : CodeAt code pc a.fixed) (clear : Clean code pc t ((a.cost hit).get .instr)) :
    a.holds (NamedScalar.view k s) = a.holds (NamedScalar.view k t) := by
  rw [Test.fixed,List.map_append] at placed
  have support := (g.fetched (placed.right.fetch (k := 0) (i := .bz a.tmp 2) rfl)).1
  simp only [supported,decide_eq_true_eq] at support
  obtain ⟨_,left,right⟩ := a.live
  obtain ⟨_,pair⟩ := h.basic g placed.left.left
    (fun _ _ _ _ _ _ path bound => clear path (Nat.lt_of_lt_of_le bound (operand_bound a hit)))
  obtain ⟨ls,rs,_⟩ := a.operands_correct s
  obtain ⟨lt,rt,_⟩ := a.operands_correct t
  rw [Test.holds,Test.holds,← ls,← rs,← lt,← rt,
    pair.reg (Nat.le_trans (Nat.le_of_lt left) support.1),
    pair.reg (Nat.le_trans (Nat.le_of_lt right) support.1)]

private theorem Sync.rows_eq {q : Cursor} (h : Sync bs w initial z start (offset entry q) s t)
    (g : Guest bs 10 start program.code) (here : Here entry q)
    (clear : Clean program.code (offset entry q) t (rows (NamedScalar.view 23 t) q)) :
    rows (NamedScalar.view 23 s) q = rows (NamedScalar.view 23 t) q := by
  cases q with
  | nil => rfl
  | cons cmd tail =>
    cases cmd with
    | branch a name =>
      obtain ⟨pre,atLine⟩ := here
      have placed : CodeAt program.code (offset entry (.branch a name :: tail)) a.fixed := by
        rw [offset_at atLine]
        have slot : CodeAt program.code (size pre)
            (a.fixed ++ [edge (size pre + a.fixed.length) (target entry name)]) := code_at atLine
        exact slot.left
      rw [rows] at clear
      rw [rows,rows,h.test g placed clear]
    | _ => rfl

/-- The local monitor is checked on every reached non-shift command,
including after an arbitrary number of intentional wraps. -/
theorem Sync.safe (h : Sync bs w initial z start 0 s t)
    (g : Guest bs 10 start program.code) (safe : Safe t) : Safe s := by
  intro q v k here ordinary past
  obtain ⟨_,old,pair⟩ := h.along g past
  have clear := safe here ordinary old
  rw [pair.rows_eq g here clear]
  exact pair.clean g clear

/-- The finite check agrees in both directions, including rejection.
The parameters `n` and `m` are actual counts, not chosen monitor fuel. -/
theorem parser (ok : verify bs = true) (addr : address bs 10 = some (imageBase+start))
    (old : Entry u y) (new : Entry w x)
    (regs : ∀ r, r ≤ 26 → (view w x).regs r = (view u y).regs r)
    (input : ProofDriver.Same (view w x).mem (view u y).mem)
    (run : Steps bs u.env start y returnIP z n) (back : Steps bs w.env start x returnIP b m) :
    TermParserGuest.checkAdds n (view u y) = true ↔ TermParserGuest.checkAdds m (view w x) = true := by
  obtain ⟨_,ip,g⟩ := TermParserGuest.verified_guest ok
  have eq : ip = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
  subst ip
  rw [TermParserGuest.checkAdds_iff ok old addr run,TermParserGuest.checkAdds_iff ok new addr back]
  have rel : Rel w x (view u y) x := ⟨new,regs,input,fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact ⟨Sync.safe (w := w) (z := b) ⟨x,m,new.rel,rel,back⟩ g,
    Sync.safe (w := w) (z := b) ⟨x,m,rel,new.rel,back⟩ g⟩

end FormLang.Stage2.HostPort.Replay
