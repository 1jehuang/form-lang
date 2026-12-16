import FormLang.Stage2.LinuxExecSeed
import FormLang.Stage2.AffineGuest
import FormLang.Stage2.LogicGuestRun

/-! Slots 13 and 15 of the verified Linux seed. For every structurally
framed input these calls return, preserve the frame and store the actual
checker bit. No initialized scratch, accepted claim, no-overflow premise,
execution trace or fuel is required. The caller is responsible for staging
the frame. Relating an erased logic frame to a formula is a separate check. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed
open SelfHost (At)

variable {bs : Bytes} {id : Nat} {w : Window} {x : State}
  {p : Isa.Stmt} {ws : List Nat} {answer : Bool}

/-- A complete direct call, including the RET and the translated input and
verdict cells in the final byte-addressed RAM. -/
def Checks (bs : Bytes) (id : Nat) (p : Isa.Stmt) (w : Window) (x : State)
    (ws : List Nat) (answer : Bool) : Prop :=
  extract bs id = some (Isa.compile p) ∧
  ∃ start n y t, address bs id = some (imageBase+start) ∧
    AffineGuest.Exec p (view w x) t ∧ Steps bs w.env start x returnIP y (n+1) ∧
    Returned w x t y start ∧ At (view w y).mem 524288 ws ∧
    (view w y).mem 524287 = answer.toNat

/-- Observation of a return from the actual table address. This does not
presuppose any source trace or relation to the expected result. -/
def Reports (bs : Bytes) (id : Nat) (w : Window) (x : State) (v : Nat) : Prop :=
  ∃ start n y, address bs id = some (imageBase+start) ∧
    Steps bs w.env start x returnIP y n ∧ (view w y).mem 524287 = v

theorem Checks.reports_iff (h : Checks bs id p w x ws answer) (ok : verify bs = true) (v : Nat) :
    Reports bs id w x v ↔ v = answer.toNat := by
  obtain ⟨_,start,n,y,_,addr,_,exec,_,_,bit⟩ := h
  constructor
  · rintro ⟨a,_,_,read,other,out⟩
    have same : start = a := Nat.add_left_cancel (Option.some.inj (addr.symm.trans read))
    subst a
    obtain ⟨_,_,file⟩ := verify_iff.mp ok
    obtain ⟨_,rfl,_⟩ := exec.boundary_unique file (.inl rfl) other (.inl rfl)
    exact out.symm.trans bit
  · intro eq; exact ⟨start,n+1,y,addr,exec,bit.trans eq.symm⟩

private theorem checks (ok : verify bs = true) (get : extract bs id = some (Isa.compile p))
    (noPort : id < 20) (entry : Entry w x) (room : 524288 + ws.length ≤ guestWords)
    (run : ∃ t, AffineGuest.Exec p (view w x) t ∧ At t.mem 524288 ws ∧
      t.mem 524287 = answer.toNat) : Checks bs id p w x ws answer := by
  obtain ⟨t,trace,saved,bit⟩ := run
  obtain ⟨start,g⟩ := verified_guest ok get noPort
  obtain ⟨n,y,exec,post⟩ := g.wrapping trace entry.rel
  exact ⟨get,start,n,y,t,g.address,trace,exec,post,post.at_mem saved room,
    (post.ram 524287 (by decide)).trans bit⟩

/-- The logic checker is not one of the extra pinned programs. Derive its
identity from the full source list, its Sys normalization and real parse. -/
theorem verified_logic_code (ok : verify bs = true) :
    extract bs 13 = some (Isa.compile LogicGuest.program) := by
  let src : Source := ⟨13, "bootstrap/logic.form", LogicGuest.source, false⟩
  have listed : src ∈ sources := List.getElem_mem (l := sources) (n := 6) (by decide)
  exact verified_sys ok listed rfl LogicGuest.source_parse

theorem verified_logic (ok : verify bs = true) (entry : Entry w x)
    (framed : LogicGuest.Framed ws) (input : At (view w x).mem LogicCheck.base ws) :
    Checks bs 13 LogicGuest.program w x ws (LogicCheck.check ws) := by
  obtain ⟨_,_,arena,_⟩ := framed.1
  exact checks ok (verified_logic_code ok) (by decide) entry
    (Nat.le_trans arena.span (by decide)) (LogicGuest.run_frame framed input)

theorem verified_logic_iff (ok : verify bs = true) (entry : Entry w x)
    (framed : LogicGuest.Framed ws) (input : At (view w x).mem LogicCheck.base ws) :
    Reports bs 13 w x 1 ↔ LogicCheck.check ws = true := by
  rw [(verified_logic ok entry framed input).reports_iff ok, eq_comm, Bool.toNat_eq_one]

private theorem affine_room {f : AffineCheck.Frame} (bounds : f.Bounded) :
    524288 + f.words.length ≤ guestWords := by
  have width (t : AffineCheck.Term) : t.words.length = 2 := by cases t <;> rfl
  have code := bounds.2.1
  have terms := bounds.2.2.2
  simp only [AffineCheck.Frame.words, List.length_cons, List.length_append, Isa.assemble_length,
    List.length_map, List.length_flatMap, width, List.map_const', List.sum_replicate_nat, guestWords]
  omega

theorem verified_affine {f : AffineCheck.Frame} (ok : verify bs = true) (entry : Entry w x)
    (bounds : f.Bounded) (input : At (view w x).mem 524288 f.words) :
    Checks bs 15 AffineGuest.program w x f.words (AffineCheck.checkFrame f.words) :=
  checks ok (verified_programs ok).2.1 (by decide) entry (affine_room bounds)
    (AffineGuest.run_frame bounds input)

/-- Reporting one is equivalent to the equation for **all** initial banks,
including aliased operands and sums which wrap modulo 2^64. -/
theorem verified_affine_iff {f : AffineCheck.Frame} (ok : verify bs = true) (entry : Entry w x)
    (bounds : f.Bounded) (input : At (view w x).mem 524288 f.words) :
    Reports bs 15 w x 1 ↔
      ∀ b, AffineCheck.run f.code b f.out = AffineCheck.rhs f.terms b := by
  have decoded := (AffineCheck.decodeFrame_iff f.words f).mpr ⟨bounds,rfl⟩
  rw [(verified_affine ok entry bounds input).reports_iff ok, eq_comm, Bool.toNat_eq_one,
    AffineCheck.checkFrame, decoded]
  exact AffineCheck.check_iff ..

end FormLang.Stage2.LinuxExec
