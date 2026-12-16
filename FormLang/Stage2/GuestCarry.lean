import FormLang.Stage2.TermGuestNativeCheck

/-!
# No-carry replay for arbitrary no-port Linux guests

Each reachable Form instruction must have a corresponding native prefix.
A bad load or store would force exit(125), incompatible with return. The
arithmetic obligation uses just the native ADD check from slot 11. `Rel`
allows the Form state to use canonical input RAM outside the mapped window.
-/
namespace FormLang.Stage2.LinuxExec.Guest
open LinuxSeed Backend
open TermGuest (NoCarry checkAdds checkAdds_iff Wrapped wrap_of_check)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}
  {code : List Isa.Instr} {slot : Nat} {s : Isa.MSt}

/-- Use the address observed at this call rather than a second entry offset. -/
theorem at_address {a : Nat} (g : Guest bs slot a code)
    (addr : LinuxSeed.address bs slot = some (imageBase+start)) : Guest bs slot start code := by
  have same : a = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
  exact same ▸ g

/-- Fault prevention follows from the actual return. The arithmetic part
comes from the ADD instruction *after* the two source register loads. -/
private theorem at_record (g : Guest bs slot start code)
    (run : Steps bs w.env start x returnIP y n) (clean : NoCarry bs w.env start x)
    {pc : Int} {z : State} {s : Isa.MSt} {i : Isa.Instr} {k : Nat}
    (reached : Steps bs w.env start x (place start pc) z k) (rel : Rel w x s z)
    (read : Isa.fetch code pc = some i) : Rv64.Safe guestWords i s := by
  have access : allowed s i = true := by
    by_cases ok : allowed s i = true
    · exact ok
    have fail := g.record read rel
    rw [ite_eq_right ok] at fail
    obtain ⟨_,exit,_⟩ := g.failure fail
    obtain ⟨_,_,file,_⟩ := g.embedded
    have bad := (run.boundary_unique file (.inl rfl) (reached.trans exit) (.inr rfl)).1
    exact (show returnIP ≠ 0x177 by decide).elim bad
  cases i with
  | basic b =>
    cases b with
    | ld | st => simp only [allowed,decide_eq_true_eq] at access; exact access
    | add d a b =>
      obtain ⟨ok,_,_,_,_,block⟩ := g.fetched read
      simp only [supported,decide_eq_true_eq] at ok
      rw [ops] at block
      obtain ⟨u,pair,_,ra,rd,_⟩ := block.pair rel ok.2.1 ok.2.2
      have clear := clean (reached.trans pair) block.tail.tail.head
      change decide ((u.reg .rax).toNat + (u.reg .rdx).toNat ≥ 2^64) = false at clear
      rw [ra,rd] at clear
      exact Nat.lt_of_not_ge (of_decide_eq_false clear)
    | _ => trivial
  | _ => trivial

private theorem from_prefix (g : Guest bs slot start code)
    (run : Steps bs w.env start x returnIP y n) (clean : NoCarry bs w.env start x)
    {pc dst : Int} {s t : Isa.MSt} {i : Isa.Instr} {c : Cost Isa.Res}
    (path : Isa.Steps code pc s dst t c)
    (here : ∃ k, Reaches bs w x start x (place start pc) s k)
    (read : Isa.fetch code dst = some i) : Rv64.Safe guestWords i t := by
  induction path with
  | refl =>
    obtain ⟨_,_,reached,rel⟩ := here
    exact at_record g run clean reached rel read
  | step f step _ ih =>
    obtain ⟨_,_,reached,rel⟩ := here
    have safe := at_record g run clean reached rel f
    obtain ⟨_,next,_⟩ := g.safe (.step f step safe .refl) rel
    exact ih ⟨_,next.pre reached⟩ read

/-- Neither incoming registers nor unobserved RAM are required to be zero. -/
theorem safe_of_return (g : Guest bs slot start code) (rel : Rel w x s x)
    (steps : Steps bs w.env start x returnIP y n) (clean : NoCarry bs w.env start x) :
    Rv64.ReachableSafe code guestWords 0 s := by
  intro pc t c i path read
  exact from_prefix g steps clean path ⟨0,x,.refl,rel⟩ read

theorem safe_of_check (g : Guest bs slot start code) (ok : verify bs = true) (rel : Rel w x s x)
    (steps : Steps bs w.env start x returnIP y n) (checked : checkAdds bs w.env n start x = true) :
    Rv64.ReachableSafe code guestWords 0 s :=
  g.safe_of_return rel steps ((checkAdds_iff ok).mp checked).2

/-- Failure of replay yields the precise overflowing instruction within
this very call, both prefix and suffix, not a possible fault on another run. -/
theorem safe_or_wrapped (g : Guest bs slot start code) (ok : verify bs = true) (rel : Rel w x s x)
    (steps : Steps bs w.env start x returnIP y n) :
    Rv64.ReachableSafe code guestWords 0 s ∨ Wrapped bs w.env start x n y := by
  cases checked : checkAdds bs w.env n start x with
  | true => exact .inl (g.safe_of_check ok rel steps checked)
  | false => exact .inr (wrap_of_check steps checked)

end FormLang.Stage2.LinuxExec.Guest
