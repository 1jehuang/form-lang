import FormLang.Machine.Access

/-! A local rule for recursion at the current CALL. No checks of the
    suspended chain are required on entry, exit or at other statements. -/
namespace FormLang.Machine.LocalRank
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor Session

/-- Only three pairs of caller/callee classes constrain local values. -/
def Call (k : Kernel.Image) (g : Frame) (s : Site) :=
  ∀ q vs, s.stmt = .call q vs → Values k g.mem g.bp (kind s.owner) (classify k q)

def Now (k : Kernel.Image) (s : State Out) :=
  ∀ x, s.out.next = .inside x → ∀ d, locate k x.pc = some (.site d) → Call k x.frame d

/-- Inductive invariant, not a premise of the execution theorem. -/
def Needs (k : Kernel.Image) (g : Frame) : Route → Prop
  | .site d => match d.stmt with
    | .enter .. => Pending k g
    | _ => Suspended k g
  | .port _ => Pending k g
  | _ => True

def Here (k : Kernel.Image) (x : Out) :=
  ∀ r, locate k x.pc = some r → Needs k x.frame r

def Held (k : Kernel.Image) (s : State Out) :=
  ∀ x, s.out.next = .inside x → Here k x

variable {i f k} {sz : Sizes} {top : Nat} {g : Frame} {s : State Out}
  {r : Route} {x : Out}

theorem data (p : Held k s) : Access.Data k s := by
  unfold Access.Data
  cases e : s.out.next with
  | outside => trivial
  | inside x =>
    intro r l
    have a := p x e r l
    cases r with
    | site t => cases st : t.stmt <;> simp only [Needs,Access.records,st] at a ⊢ <;> trivial
    | _ => exact a

theorem here (h : Kernel.Admitted i f k) (v : Valid k r) (pc : x.pc = r.pc k.raw)
    (p : Needs k x.frame r) : Here k x := by
  intro t hit
  unfold locate at hit
  have m := List.mem_of_find?_eq_some hit
  have vt : Valid k t := by
    cases t <;> simp [routes,List.mem_map,Valid,Primitives.Op.present] at m ⊢ <;> assumption
  have test := List.find?_some hit
  rw [GateOrigins.unique h.toCertified vt v ((beq_iff_eq.mp test).trans pc)]
  exact p

theorem resume (h : Kernel.Admitted i f k) {q : Nat}
    (u : Back k sz top x.frame.mem x.frame.bp x.frame.sp x.pc q)
    (p : Records k x.frame.mem x.frame.bp x.pc) : Here k x := by
  generalize ep : x.pc = pc at u p
  generalize eb : x.frame.bp = bp at u p
  generalize es : x.frame.sp = sp at u
  cases u with
  | start => exact here h (r := .startReturn) trivial ep trivial
  | trap => exact here h (r := .trapReturn) trivial ep trivial
  | @call s q vs bp sp prior ms call _ _ _ =>
    obtain ⟨z,ev⟩ : ∃ z, s.stmt.eval s.fall x.frame (Observable.regs x) = some z := by
      rw [call]; exact ⟨_,rfl⟩
    have post := Edges.closed h.edges ms ev
    simp only [Edges.Post,call] at post
    obtain ⟨t,mt,_,next,ne,_⟩ := post.2.2.2
    refine here h (r := .site t) mt (ep.trans next.symm) ?_
    have a : Suspended k x.frame := by
      unfold Suspended
      rw [eb]
      exact previous p ms call
    cases st : t.stmt <;> simp only [Needs,st] <;> try exact a
    exact (ne _ _ st).elim

end FormLang.Machine.LocalRank
