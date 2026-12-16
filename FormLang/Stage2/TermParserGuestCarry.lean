import FormLang.Stage2.TermParserGuestLinux
import FormLang.Stage2.TermGuestNativeCheck

/-!
# What an arithmetic exception for slot 10 would have to be

Unlike slot 11, rejecting every ADD with carry would reject ordinary
successful quoting. Locate a possible residual carry within the actual
execution of a non-shift command, including the native prefix, operand
loads, ADD and continuation to the same observed return state.
-/
namespace FormLang.Stage2.TermParserGuest
open LinuxExec LinuxSeed

variable {bs : Artifact.Bytes} {start n : Nat} {w : Window} {x y : State}

/-- Retain the program point and both loaded source registers. The command
is **not** one of the wrapping forms handled directly in `step_records`.
The count in `rows` is in Form records. `before` and `after` count x86
instructions of the observed call, including padding and return. -/
def UnexpectedCarry (bs : Artifact.Bytes) (w : Window) (x : State) (start n : Nat) (y : State) : Prop :=
  ∃ q s k j t h d a b,
    NamedControl.Here B.entry q ∧ shift q = false ∧
    Records program.code 0 (view w x) (NamedControl.offset B.entry q) s k ∧
    Records program.code (NamedControl.offset B.entry q) s j t h ∧ h < rows (NamedScalar.view 23 s) q ∧
    Isa.fetch program.code j = some (.basic (.add d a b)) ∧
    ∃ z before after, before+1+after = n ∧
      Steps bs w.env start x (place start j+8) z before ∧ fetch bs (place start j+8) = some .addAD ∧
      (z.reg .rax).toNat = t.regs a ∧ (z.reg .rdx).toNat = t.regs b ∧ z.add.cf = true ∧
      Steps bs w.env (place start j+8+3) z.add returnIP y after

theorem UnexpectedCarry.wrapped (bad : UnexpectedCarry bs w x start n y) :
    TermGuest.Wrapped bs w.env start x n y := by
  obtain ⟨_,_,_,j,_,_,_,_,_,_,_,_,_,_,_,z,i,r,count,steps,read,_,_,set,rest⟩ := bad
  exact ⟨place start j+8,z,i,r,count,steps,read,set,rest⟩

private theorem reached {pc dst : Int} {s t : Isa.MSt} {k : Nat}
    (guest : Guest bs 10 start program.code) (run : Steps bs w.env start x returnIP y n)
    (path : Records program.code pc s dst t k)
    (here : ∃ m, Reaches bs w x start x (place start pc) s m) :
    ∃ m, Reaches bs w x start x (place start dst) t m := by
  induction path with
  | refl => exact here
  | step f _ ih =>
    obtain ⟨_,_,steps,rel⟩ := here
    have one := guest.record f rel
    split at one
    · exact ih ⟨_,one.pre steps⟩
    · obtain ⟨_,_,file,_⟩ := guest.embedded
      obtain ⟨_,exit,_⟩ := guest.failure one
      have bad := (run.boundary_unique file (.inl rfl) (steps.trans exit) (.inr rfl)).1
      exact (show returnIP ≠ 0x177 by decide).elim bad

/-- No address-safety hypothesis is needed to localize the carry. Once a
return is known, the fault endpoint cannot have been reached on its path. -/
theorem safe_iff (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 10 = some (imageBase+start)) (run : Steps bs w.env start x returnIP y n) :
    Safe (view w x) ↔ ¬ UnexpectedCarry bs w x start n y := by
  constructor
  · intro safe bad
    obtain ⟨q,s,k,j,t,h,d,a,b,here,regular,past,localPath,lt,op,z,_,_,_,_,_,ra,rd,carry,_⟩ := bad
    change decide ((z.reg .rax).toNat + (z.reg .rdx).toNat ≥ 2^64) = true at carry
    rw [ra,rd] at carry
    exact Nat.not_le_of_lt (safe here regular past localPath lt op) (of_decide_eq_true carry)
  · intro clear q s k here regular past j t h d a b localPath lt op
    apply Nat.lt_of_not_ge
    intro large
    apply clear
    obtain ⟨_,ip,g⟩ := verified_guest ok
    have same : ip = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
    subst ip
    obtain ⟨_,_,file,_⟩ := g.embedded
    obtain ⟨_,_,path,rel⟩ := reached g run (past.trans localPath) ⟨0,x,.refl,entry.rel⟩
    obtain ⟨supported,_,_,_,_,block⟩ := g.fetched op
    simp only [LinuxSeed.supported,decide_eq_true_eq] at supported
    rw [ops] at block
    obtain ⟨z,reads,_,ra,rd,_⟩ := block.pair rel supported.2.1 supported.2.2
    have add : Steps bs w.env (place start j+8) z (place start j+8+3) z.add 1 :=
      block.tail.tail.one rfl
    obtain ⟨r,tail,count⟩ := after_native file ((path.trans reads).trans add) run
    refine ⟨q,s,k,j,t,h,d,a,b,here,regular,past,localPath,lt,op,z,_,r,count.symm,
      path.trans reads,block.tail.tail.head,ra,rd,?_,tail⟩
    change decide ((z.reg .rax).toNat + (z.reg .rdx).toNat ≥ 2^64) = true
    rw [ra,rd]; exact decide_eq_true large

end FormLang.Stage2.TermParserGuest
