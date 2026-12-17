import FormLang.Stage2.HostedCompileAssembleInput

/-!
# The Sys input actually sent by slot 23

The assembler is not a second parser for the compiler. Both language
paths enter here with the very same counted bytes. The reset supplies
the trailing zero, even if the old guest memory was dirty. The caller
selects between the internal compiler and the reference runner *after*
that copy, using the preserved control word at 131.
-/
namespace FormLang.Stage2.HostedCompile.Raw
open SelfHost SelfHost.Stage1 ProofDriver
open HostedProof (Guest Reset Dispatch reply reply_low guest_reply)
open Assemble (counter staged)

variable {s : St} {m g : RAM} {xs : List Nat} {i : Nat}

structure Input (s : St) (xs : List Nat) : Prop where
  base : s.regs R.base = 17301504
  data : At s.mem 3500000 xs
  len : s.regs R.n = xs.length
  pos : 0 < xs.length
  bound : xs.length ≤ 131072

def counted (s : St) := Isa.upd s.mem 77 (s.regs R.n)
def request (s : St) (xs : List Nat) := staged (counted s) xs
def ready (s : St) (xs : List Nat) := counter s (request s xs) xs.length

def choose : Code :=
  .branch ⟨.load (.lit 131), .eq, .lit 0⟩ Label.internal.bytes ::
  .scalar (.store (.lit 75) (.lit 622)) :: B.before_347

theorem copy (pre : Input s xs) :
    ∃ r, Run B.raw s choose (ready s xs) [r] ∧ Reset r := by
  let fresh := reply (counted s) 1 (fun _ => 0)
  have data : At fresh 3500000 xs := by
    refine At_frame pre.data ?_
    intro k lo hi
    have := pre.bound
    rw [show fresh = reply (counted s) 1 (fun _ => 0) from rfl,
      reply_low _ _ _ (by omega) (by omega),counted,Isa.upd,ite_eq_right (by omega)]
  have init : Run B.raw s B.compiler_input (counter s fresh 0)
      [⟨1,Isa.upd (counted s) 9999 1,fresh⟩] :=
    Run.slot (Run.call fresh (Run.assign trivial (Run.label Run.refl)))
  exact ⟨_,init.thenSilent (Assemble.copyInput .compiler_input choose rfl s pre.base data
    pre.len pre.pos pre.bound),HostedProof.reset _⟩

theorem input (s : St) (xs : List Nat) : Guest (request s xs) (write (fun _ => 0) 524288 xs) :=
  (guest_reply (counted s) 1 (fun _ => 0)).write 524288 xs

theorem low (s : St) (xs : List Nat) (lo : i < 16777216) (off : i ≠ 9999) :
    request s xs i = counted s i := by
  rw [request,staged,write_out (.inl (by omega)),reply_low _ _ _ lo off]

theorem control (s : St) (xs : List Nat) : (ready s xs).mem 131 = s.mem 131 :=
  low s xs (by decide) (by decide)

def returned (s : St) (xs : List Nat) (g : RAM) :=
  counter s (reply (request s xs) 7 g) xs.length

/-- The command-7 response is arbitrary. The header tests that follow
are not preconditions of the path to the label after this call. -/
theorem internal (pre : Input s xs) (localSeed : s.mem 131 = 0) (g : RAM) :
    ∃ r d, Run B.raw s B.compiled (returned s xs g) [r,d] ∧ Reset r ∧
      Dispatch 7 (write (fun _ => 0) 524288 xs) g d := by
  obtain ⟨r,path,reset⟩ := copy pre
  refine ⟨r,_,path.trans ?_,reset,HostedProof.dispatch (input s xs) 7 g⟩
  exact Run.yes (l := .internal) (decide_eq_true ((control s xs).trans localSeed))
    ⟨trivial,of_decide_eq_true rfl⟩ trivial (Run.call _ (Run.label Run.refl))

theorem guest (s : St) (xs : List Nat) (g : RAM) : Guest (returned s xs g).mem g :=
  guest_reply _ _ _

theorem frame (s : St) (xs : List Nat) (g : RAM) (lo : i < 16777216) (off : i ≠ 9999) :
    (returned s xs g).mem i = counted s i := (reply_low _ _ _ lo off).trans (low s xs lo off)

theorem length (pre : Input s xs) (g : RAM) : (returned s xs g).mem 77 = xs.length :=
  (frame _ _ _ (by decide) (by decide)).trans pre.len

theorem keep (s : St) (xs : List Nat) (g : RAM) (a : Nat) (lo : 9999 < a) (hi : a < 16777216) :
    (returned s xs g).mem a = s.mem a := by
  rw [frame _ _ _ hi (by omega),counted,Isa.upd,ite_eq_right (by omega)]

theorem regs (s : St) (xs : List Nat) (g : RAM) (r : Fin 23) (off : r ≠ R.p) :
    (returned s xs g).regs r = s.regs r := by
  simp [returned,counter,setReg,serve,HostPort.setReg,HostPort.serve,off]

/-- The reference route issues 26, not 7. Its caller continues only after
both result tests, regardless of any output left by an earlier call. -/
def referenceRequest (s : St) (xs : List Nat) := Isa.upd (Isa.upd (request s xs) 75 622) 9999 26

def referencePC (m : RAM) := if m 8101 = 1 ∧ m 8102 ≠ 0 then B.compiled else B.halt

private theorem referenceStatus (s : St) : Run B.after_347 s (referencePC s.mem) s [] := by
  have a : HostPort.SafeExpr (n := 23) (b := true) (.load (.lit 8101)) s := ⟨trivial,of_decide_eq_true rfl⟩
  have b : HostPort.SafeExpr (n := 23) (b := true) (.load (.lit 8102)) s := ⟨trivial,of_decide_eq_true rfl⟩
  by_cases ok : s.mem 8101 = 1
  · refine Run.no (decide_eq_false (fun h => h ok : ¬ s.mem 8101 ≠ 1)) a trivial ?_
    by_cases more : s.mem 8102 = 0
    · rw [referencePC,ite_eq_right (fun h => h.2 more)]
      exact Run.yes (l := .halt) (decide_eq_true more) b trivial Run.refl
    rw [referencePC,ite_eq_left ⟨ok,more⟩]
    exact Run.no (decide_eq_false more) b trivial (Run.jump (l := .compiled) Run.refl)
  rw [referencePC,ite_eq_right (fun h => ok h.1)]
  exact Run.yes (l := .halt) (decide_eq_true ok) a trivial Run.refl

theorem reference (pre : Input s xs) (external : s.mem 131 ≠ 0) (m : RAM) :
    ∃ r, Run B.raw s (referencePC m) (counter s m xs.length)
        [r,⟨26,referenceRequest s xs,m⟩] ∧ Reset r ∧
      Guest (referenceRequest s xs) (write (fun _ => 0) 524288 xs) := by
  obtain ⟨r,path,reset⟩ := copy pre
  refine ⟨r,path.trans ?_,reset,((input s xs).low (k := 75) (by decide) 622).low (by decide) _⟩
  have miss : (ready s xs).mem 131 ≠ 0 := (control s xs).symm ▸ external
  exact Run.no (decide_eq_false miss) ⟨trivial,of_decide_eq_true rfl⟩ trivial
    (Run.slot (Run.call m (referenceStatus (counter s m xs.length))))

end FormLang.Stage2.HostedCompile.Raw
