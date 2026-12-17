import FormLang.Stage2.RegisterGuestBodyLimit
import FormLang.Stage2.RegisterGuestLayout

/-!
# Recover the global row, scratch and label guards from local execution

A valid first pass need not link. Conversely, to certify a failed first
pass it is sufficient to exhibit a single failed guard anywhere in the
parsed body. The order below follows actual calls and LF tests. There is
no side computation which rejects the file before the first failed line.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}
variable {rs : List MarkedRow} {n m entry : Nat} {r : Stmt n m} {rows : List Wire.Row}
  {ws : List Nat} {tab : NamedControl.Table} {names : List Bytes}
variable {ss : List (Stmt ns.length vs.length)}
open Pass (Rejected)

/-- The record stream grows by at most the size of the wire code. Thus
its protection is available even on an arbitrarily long failing suffix. -/
def Space (rows : List Wire.Row) (ws : List Nat) := ws.length ≤ 4 * rows.length

theorem space_init (vs : Names) : Space (Wire.fences (Pass.slots vs)) (Pass.vinit vs) := by
  unfold Space
  rw [Wire.length_fences]
  unfold Pass.slots Pass.vinit
  split <;> simp <;> omega

theorem Space.advance (bound : Space rows ws) (r : Stmt n m) :
    Space (rows ++ Wire.stmt r) (ws ++ r.record) := by
  unfold Space at *
  rw [List.length_append,List.length_append,Wire.length_stmt]
  cases r with
  | control => simp only [Stmt.record,List.length_nil]; omega
  | vector a =>
    have len : a.record.length = 4 := by
      cases a with
      | store => rfl
      | assign _ rhs => cases rhs <;> rfl
    rw [Stmt.record,len,Stmt.width,NamedVector.Action.slots]
    split <;> omega

theorem Frame.full (f : Frame d ns vs rs s entry rows ws) (bad : 75536 ≤ s.regs R.pc) :
    Rejected B.next_line s := ⟨_,Dispatch.full f.tape.1.code bad,f.split,f.total⟩

theorem Frame.line (f : Frame d ns vs (ts :: rs) s entry rows ws) (bound : Space rows ws)
    (prior : s.regs R.pc < 75536) : Input d ns vs ts s := by
  have pc := f.pc
  unfold ptr at pc; unfold Space at bound
  exact f.input (by omega)

structure Advanced (d : Dict) (ns vs : Names) (rs : List MarkedRow) (ts : MarkedRow)
    (s t : St) (entry : Nat) (rows : List Wire.Row) (ws : List Nat)
    (c : Stmt ns.length vs.length) : Prop where
  step : Step d c ts s t
  next : Frame d ns vs rs t entry (rows ++ Wire.stmt c) (ws ++ c.record)
  pc : t.regs R.pc < 75536
  cursor : t.regs R.cursor ≤ 1500000
  safe : c.Safe
  fresh : ∀ x, c.binds = some x → s.mem (d x + 4) = 0

theorem Frame.progress (f : Frame d ns vs (ts :: rs) s entry rows ws) (bound : Space rows ws)
    (form : NamedVector.Form ns vs ts c) :
    (∃ t, Advanced d ns vs rs ts s t entry rows ws c) ∨ Rejected B.next_line s := by
  by_cases prior : s.regs R.pc < 75536
  · rcases step_or_halt (f.line bound prior) form with ⟨t,h,pc,safe,fresh⟩ | halt
    · have high : t.regs R.cursor ≤ 1500000 := by
        have size := bound.advance c
        unfold Space at size
        rw [List.length_append,List.length_append,Wire.length_stmt] at size
        have addr := f.pc; unfold ptr at addr
        rw [h.pc] at pc
        rw [h.cursor,f.cursor]; omega
      exact .inl ⟨t,h,f.advance h pc high,pc,high,safe,fresh⟩
    · exact .inr (halt.rejected f.split f.total)
  · exact .inr (f.full (by omega))


structure Guards (d : Dict) (s : St) (k : Nat) (ss : List (Stmt n m)) : Prop where
  safe : ∀ r ∈ ss, r.Safe
  room : k + NamedVector.size ss < 16384
  distinct : (NamedVector.labels ss).Nodup
  free : ∀ x ∈ NamedVector.labels ss, d x ≠ 0 ∧ s.mem (d x + 4) = 0

theorem Advanced.recover (f : Frame d ns vs (ts :: rs) s entry rows ws)
    (a : Advanced d ns vs rs ts s t entry rows ws c)
    (tail : Guards d t (rows ++ Wire.stmt c).length ss) : Guards d s rows.length (c :: ss) := by
  have clear (x) (hit : x ∈ NamedVector.labels ss) :
      c.binds ≠ some x ∧ d x ≠ 0 ∧ s.mem (d x + 4) = 0 := by
    obtain ⟨known,zero⟩ := tail.free x hit
    rw [a.step.label f.sym (by have := a.pc; omega) a.cursor x known] at zero
    have absent : c.binds ≠ some x := by
      intro yes
      rw [ite_eq_left yes] at zero
      have pc := f.pc; unfold ptr at pc; omega
    exact ⟨absent,known,(ite_eq_right absent).symm.trans zero⟩
  refine ⟨List.forall_mem_cons.mpr ⟨a.safe,tail.safe⟩,?_,?_,?_⟩
  · have last := tail.room
    rwa [List.length_append,Wire.length_stmt,Nat.add_assoc] at last
  · have nd := tail.distinct
    rw [NamedVector.labels,List.filterMap_cons]
    cases eq : c.binds with
    | none => exact nd
    | some x => exact List.nodup_cons.mpr ⟨fun mem => (clear x mem).1 eq,nd⟩
  · intro x mem
    rcases (label_cons x).mp mem with hit | hit
    · exact ⟨a.step.binder x hit,a.fresh x hit⟩
    · exact (clear x hit).2

theorem guards_or_halt (f : Frame d ns vs rs s entry rows ws) (space : Space rows ws)
    (form : NamedVector.Body ns vs rs ss) : Guards d s rows.length ss ∨ Rejected B.next_line s := by
  induction ss generalizing s rs rows ws with
  | nil =>
    by_cases room : rows.length < 16384
    · exact .inl ⟨by simp,room,by simp [NamedVector.labels],by simp [NamedVector.labels]⟩
    · have pc := f.pc; unfold ptr at pc
      exact .inr (f.full (by omega))
  | cons c ss ih =>
    cases rs with
    | nil => contradiction
    | cons ts rs =>
      rcases f.progress space form.1 with ⟨t,a⟩ | bad
      · rcases ih a.next (space.advance c) form.2 with more | bad
        · exact .inl (a.recover f more)
        · exact .inr (bad.prepend a.step.path)
      · exact .inr bad

theorem decide_body (a : ReadyBody d ns vs rs s) (form : NamedVector.Body ns vs rs ss) :
    Guards d s (Pass.slots vs) ss ∨ Rejected B.next_line s := by
  have either := guards_or_halt (begin_frame a) (space_init vs) form
  rwa [Wire.length_fences] at either

end FormLang.Stage2.RegisterGuest.Body
