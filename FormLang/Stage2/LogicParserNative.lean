import FormLang.Stage2.LogicParserGuestExecute
import FormLang.Stage2.GuestCarry

/-!
# Slot 12 at the Linux private call boundary

The checked ELF determines the guest, the entry address and all native
instructions. The forward theorem uses the natural ISA's dynamic bounds.
For an observed return only a native ADD carry can obstruct this proof.
Neither direction assumes a parser or checker success. The caller still
provides the ABI entry and the bounded NUL-terminated packet.
-/
namespace FormLang.Stage2.LogicParserGuest
open LinuxSeed
open LinuxExec (Window State Entry Rel view Steps returnIP Returned)
open SelfHost (At)
open ProofJobs (Cells)

abbrev Safe (s : Isa.MSt) := Backend.Rv64.ReachableSafe program.code guestWords 0 s

/-- The instruction count includes RET. `s` can use canonical RAM outside
the guest window. `Returned` relates every in-range word, preserves the
outside byte frame and accounts for the private call's return word. -/
structure NativeTrace (bs : Artifact.Bytes) (w : Window) (x : State) (start n : Nat)
    (y : State) (s : Isa.MSt) (text : Cells) : Prop where
  entry : Rel w x s x
  address : LinuxSeed.address bs 12 = some (imageBase+start)
  extract : LinuxSeed.extract bs 12 = some program.code
  native : Steps bs w.env start x returnIP y n
  result : ∃ t c, Isa.StepsF
    (Isa.fetchW (Isa.loadImg s.mem 0 (Isa.assemble program.code)) 0 program.code.length)
    0 s program.code.length t c ∧ Returned w x t y start ∧
    2*c.get .instr+1 ≤ n ∧ n ≤ 16*c.get .instr+1 ∧ Report text t.mem

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}
  {s : Isa.MSt} {text : Cells}

theorem NativeTrace.report (trace : NativeTrace bs w x start n y s text) :
    Report text (view w y).mem := by
  obtain ⟨_,_,_,post,_,_,out⟩ := trace.result
  exact out.window fun i hi => post.ram i (Nat.lt_trans hi (by decide : 2073154 < guestWords))

/-- From a staged packet to an actual RET. For direct physical input use
`entry.rel`. No separate execution, fuel or result premise is needed. -/
theorem verified_run (verified : verify bs = true) (rel : Rel w x s x) (safe : Safe s)
    (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text) :
    ∃ start n y, NativeTrace bs w x start n y s text := by
  obtain ⟨_,start,g⟩ := verified_guest verified
  obtain ⟨get,t,c,trace,out⟩ := verified_execute_packet verified data cap nz s.mem 0
  obtain ⟨n,y,steps,post,lo,hi⟩ := g.complete trace safe rel
  exact ⟨start,n+1,y,rel,g.address,get,steps,t,c,trace,post,
    Nat.succ_le_succ lo,Nat.succ_le_succ hi,out⟩

/-- Determinism at the two private endpoints identifies both the state
and count of any observed return with the forward execution. -/
theorem trace_of_return (verified : verify bs = true) (rel : Rel w x s x) (safe : Safe s)
    (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (addr : address bs 12 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    NativeTrace bs w x start n y s text := by
  obtain ⟨a,k,z,trace⟩ := verified_run verified rel safe data cap nz
  have same : a = start := Nat.add_left_cancel (Option.some.inj (trace.address.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp verified
  obtain ⟨_,rfl,rfl⟩ := steps.boundary_unique file (.inl rfl) trace.native (.inl rfl)
  exact trace

theorem verified_return (verified : verify bs = true) (entry : Entry w x) (safe : Safe (view w x))
    (data : At (view w x).mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (addr : address bs 12 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Report text (view w y).mem :=
  (trace_of_return verified entry.rel safe data cap nz addr steps).report

/-- Without arithmetic hypotheses the only residual is an ADD that set
CF within this very run, with its fetched prefix and suffix. -/
theorem report_or_wrapped (verified : verify bs = true) (entry : Entry w x)
    (data : At (view w x).mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (addr : address bs 12 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Report text (view w y).mem ∨ TermGuest.Wrapped bs w.env start x n y := by
  obtain ⟨_,_,g⟩ := verified_guest verified
  exact ((g.at_address addr).safe_or_wrapped verified entry.rel steps).imp_left fun safe =>
    verified_return verified entry safe data cap nz addr steps

/-- Executable replay from bytes and the initial x86 state discharges both
the native trace and its range and non-wrapping obligations. -/
theorem replay_report (verified : verify bs = true) (entry : Entry w x)
    (data : At (view w x).mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (addr : address bs 12 = some (imageBase+start))
    (check : TermGuest.replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ Report text (view w y).mem := by
  obtain ⟨steps,clean⟩ := (TermGuest.replay_iff verified).mp check
  obtain ⟨_,_,g⟩ := verified_guest verified
  have safe : Safe (view w x) := (g.at_address addr).safe_of_return entry.rel steps clean
  exact ⟨steps,verified_return verified entry safe data cap nz addr steps⟩

end FormLang.Stage2.LogicParserGuest
