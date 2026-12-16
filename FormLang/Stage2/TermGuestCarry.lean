import FormLang.Stage2.TermGuest
import FormLang.Stage2.TermGuestNativeCheck

/-!
# Discharging reachable safety from a native observation

On a completed call, *no* memory-range premise is needed. A bad guest
address would have forced the disjoint exit(125) endpoint. The remaining
side condition is given a check using just the native decoder, machine
state and primitive instruction count. It is not a test of the verdict.
-/
namespace FormLang.Stage2.TermGuest
open LinuxSeed LinuxExec
open Backend

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}
  {code : List Isa.Instr} {slot : Nat}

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

/-- A completed slot-11 call with no native ADD carry discharges all the
Form-side bounds, including those for accesses to dirty RAM. -/
theorem safe_of_return (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (clean : NoCarry bs w.env start x) : Safe w x := by
  obtain ⟨_,a,g⟩ := verified_guest ok
  have same : a = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
  subst a
  intro pc t c i path read
  exact from_prefix g steps clean path ⟨0,x,.refl,entry.rel⟩ read

theorem safe_of_check (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (checked : checkAdds bs w.env n start x = true) : Safe w x :=
  safe_of_return ok entry addr steps ((checkAdds_iff ok).mp checked).2

theorem accept_of_check (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (checked : checkAdds bs w.env n start x = true) (flag : (view w y).mem 524287 = 1) :
    ∃ u left, TermHeap.Accept (view w x).mem u left ∧ (view w y).mem 524286 = u.mem 524286 ∧
      ∀ a, a < guestWords → (view w y).mem a = u.mem a :=
  accept_of_return ok entry (safe_of_check ok entry addr steps checked) addr steps flag

/-- With just a native return, the exact residual is a reached ADD whose
carry flag is set, with its prefix and suffix in this very execution. -/
theorem safe_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Safe w x ∨ Wrapped bs w.env start x n y := by
  cases checked : checkAdds bs w.env n start x with
  | true => exact .inl (safe_of_check ok entry addr steps checked)
  | false => exact .inr (wrap_of_check steps checked)

/-- No assumption on natural addition or memory addresses. A spurious
acceptance would require an actual native carry event. -/
theorem accept_or_wrapped (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (flag : (view w y).mem 524287 = 1) :
    (∃ u left, TermHeap.Accept (view w x).mem u left ∧ (view w y).mem 524286 = u.mem 524286 ∧
      ∀ a, a < guestWords → (view w y).mem a = u.mem a) ∨ Wrapped bs w.env start x n y :=
  (safe_or_wrapped ok entry addr steps).imp_left fun safe =>
    accept_of_return ok entry safe addr steps flag

/-- Direct executable criterion. Neither a native nor a Form execution
trace, nor even the output bit, is an input premise. -/
theorem replay_verdict (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 11 = some (imageBase+start)) (checked : replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ ∃ t, Returned w x t y start ∧
      Verdict (view w x).mem t.mem := by
  obtain ⟨run,clean⟩ := (replay_iff ok).mp checked
  exact ⟨run,verified_return ok entry (safe_of_return ok entry addr run clean) addr run⟩

end FormLang.Stage2.TermGuest
