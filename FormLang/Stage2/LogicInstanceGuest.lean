import FormLang.Stage2.LogicInstanceGuestLabels
import FormLang.Stage2.LogicInstanceGuestSource

/-!
# Slot 12: from `parsed` to halt

The input is the formula reader's physical handoff. `publication_or_reject`
constructs a path to halt without any assumption of acceptance, a proposed
instance table, a preflight result or a declaration verdict. `publication`
identifies the frame on an already observed successful path. Neither result
claims that the script proves the statement: checking is a separate guest.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open LogicCheck SelfHost SelfHost.Stage1
open Tactics (Rejected)

/-- Preserve both the interner's triple start and the actual number of
numbered indices. Even a failed resource check must leave length zero. -/
theorem execute (d : Plan) {raw : List Nat} {goal : Formula}
    (script : Script d.src raw) (root : Seen d.name d.src (d.src.regs R.node) goal) :
    Rejected B.parsed d.src ∨ ∃ u, Success B.parsed d.src u ∧
      let w := ProofDriver.read u.mem 1048576 (u.mem 524287)
      ProofLogic.Framed w raw ∧ ∃ L hi, Represents w L ∧ w[1]?.bind L = some goal ∧
        ProofLogic.Footprint w L d.first hi d.width := by
  rcases beforePublish d with bad | ⟨core,s,pre,post,pack⟩
  · exact .inl bad
  refine .inr ⟨publish s,⟨(pre.trans post).trans (publish_run s),(publish_status s).1⟩,?_⟩
  dsimp only
  rw [publish_read]
  exact ⟨pack.framed script,marks d core,core.regs R.out,pack.represents,pack.entry root,
    pack.footprint⟩

variable {s u : St} {initial : Nat → Nat} {addr : Radix.Names} {f : Radix.Table} {v : Nat}
  {claim : LogicLedger.Statement} {ind : Option Nat} {steps : List Tactic}

/-- No assumed verdict. In the success branch, *the same final RAM* at
`halt` supplies both the published length and every word of the slice. -/
theorem publication_or_reject (inv : Radix.Inv addr s f) (dict : Dictionary initial addr)
    (binders : Climb.Binders addr v f) (root : Climb.RootValue addr f claim ind (s.regs R.node))
    (count : s.mem 1048576 = steps.length) (first : s.mem 5002 = 524290 + 3*steps.length)
    (data : At s.mem 1048578 (LogicSource.pack steps)) (lo : 0 < steps.length)
    (hi : steps.length ≤ 8192) (small : ∀ x ∈ LogicSource.pack steps, x < 2^64) :
    Rejected B.parsed s ∨ ∃ u, Success B.parsed s u ∧
      let w := ProofDriver.read u.mem 1048576 (u.mem 524287)
      ProofLogic.Framed w (LogicSource.pack steps) ∧ ∃ L a b n, Represents w L ∧
        w[1]?.bind L = some (ProofLogic.goalOf claim ind) ∧ ProofLogic.Footprint w L a b n := by
  have script : Script s (LogicSource.pack steps) :=
    ⟨by rw [count]; exact ⟨lo,hi⟩,by rw [count,LogicSource.pack_length],
      by rw [LogicSource.pack_length,first],data,small⟩
  obtain ⟨d,rfl,seen⟩ := plan_of_output inv dict binders root
  rcases execute d script seen with bad | ⟨t,ok,fr,L,b,rep,lab,foot⟩
  · exact .inl bad
  · exact .inr ⟨t,ok,fr,L,d.first,b,d.width,rep,lab,foot⟩

/-- Terminal uniqueness in the same resolved guest, via `Run.after`. -/
theorem terminal_unique {p : Cursor} {t : St} (x : Run p s B.halt t)
    (y : Run p s B.halt u) : t = u := by
  obtain ⟨_,path⟩ := y.after x
  cases path with
  | refl => rfl
  | step one _ => cases one

/-- Inversion for the observed slot-12 path. The radix and script premises
are exactly pre-erasure data, never assertions about the resulting packet. -/
theorem publication (inv : Radix.Inv addr s f) (dict : Dictionary initial addr)
    (binders : Climb.Binders addr v f) (root : Climb.RootValue addr f claim ind (s.regs R.node))
    (count : s.mem 1048576 = steps.length) (first : s.mem 5002 = 524290 + 3*steps.length)
    (data : At s.mem 1048578 (LogicSource.pack steps)) (lo : 0 < steps.length)
    (hi : steps.length ≤ 8192) (small : ∀ x ∈ LogicSource.pack steps, x < 2^64)
    (ok : Success B.parsed s u) :
    let w := ProofDriver.read u.mem 1048576 (u.mem 524287)
    ProofLogic.Framed w (LogicSource.pack steps) ∧ ∃ L a b n, Represents w L ∧
      w[1]?.bind L = some (ProofLogic.goalOf claim ind) ∧ ProofLogic.Footprint w L a b n := by
  rcases publication_or_reject inv dict binders root count first data lo hi small with bad | ⟨t,r,post⟩
  · exact False.elim (bad.incompatible ok)
  · cases terminal_unique r.run ok.run
    exact post

end FormLang.Stage2.LogicParserGuest.Instances
