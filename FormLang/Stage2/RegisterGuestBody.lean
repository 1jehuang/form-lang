import FormLang.Stage2.RegisterGuestBodyFrame

/-!
# Execute the running assembler's complete first pass

A pending label has a zero field. When it leaves the unconsumed suffix,
its field becomes the address of exactly the preceding wire prefix. This
argument works even for unresolved references, adjacent labels and labels
at end of input. It never assumes that the second pass succeeds.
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


def Pending (d : Dict) (s : St) (tab : NamedControl.Table) (names : List Bytes) :=
  ∀ x, d x ≠ 0 → s.mem (d x + 4) = if x ∈ names then 0 else tab x

def Placed (tab : NamedControl.Table) (k : Nat) (ss : List (Stmt n m)) :=
  ∀ pre x post, ss = pre ++ .control (.label x) :: post → tab x = ptr (k + NamedVector.size pre)

theorem placed_tail {k} (a : Placed tab k (c :: ss)) : Placed tab (k + c.width) ss := by
  intro pre x post eq
  have h := a (c :: pre) x post (congrArg (c :: ·) eq)
  rwa [NamedVector.size,← Nat.add_assoc] at h

theorem placed_head {k} (a : Placed tab k (c :: ss)) {x} (hit : c.binds = some x) :
    tab x = ptr k := by
  cases c with
  | vector => contradiction
  | control u =>
    cases u with
    | label y =>
      have eq : y = x := Option.some.inj hit
      subst y
      exact a [] x ss rfl
    | _ => contradiction

theorem label_cons (x : Bytes) :
    x ∈ NamedVector.labels (c :: ss) ↔ c.binds = some x ∨ x ∈ NamedVector.labels ss := by
  simp [NamedVector.labels,List.mem_filterMap]

theorem Pending.fresh (fields : Pending d s tab (NamedVector.labels (c :: ss)))
    (x : Bytes) (hit : c.binds = some x) (known : d x ≠ 0) : s.mem (d x + 4) = 0 := by
  rw [fields x known,ite_eq_left ((label_cons x).mpr (.inl hit))]

private theorem distinct_tail (nd : (NamedVector.labels (c :: ss)).Nodup) :
    (NamedVector.labels ss).Nodup ∧ (∀ x, c.binds = some x → x ∉ NamedVector.labels ss) := by
  unfold NamedVector.labels at *
  rw [List.filterMap_cons] at nd
  cases hit : c.binds with
  | none => rw [hit] at nd; exact ⟨nd,fun _ h => nomatch h⟩
  | some x =>
    rw [hit] at nd
    have pair := List.nodup_cons.mp nd
    exact ⟨pair.2,fun y h => (Option.some.inj h : x = y) ▸ pair.1⟩

theorem Pending.advance (fields : Pending d s tab (NamedVector.labels (c :: ss)))
    (nd : (NamedVector.labels (c :: ss)).Nodup) (sym : Symbols d ns vs s.mem)
    (addr : ∀ x, c.binds = some x → tab x = s.regs R.pc) (h : Step d c ts s t)
    (room : t.regs R.pc < 75536) (space : t.regs R.cursor ≤ 1500000) :
    Pending d t tab (NamedVector.labels ss) := by
  intro x known
  rw [h.label sym (by omega) space x known]
  by_cases hit : c.binds = some x
  · rw [ite_eq_left hit,ite_eq_right ((distinct_tail nd).2 _ hit),addr x hit]
  · simp only [ite_false,fields _ known,label_cons,hit,false_or]


theorem binder_known (a : Input d ns vs ts s) (form : NamedVector.Form ns vs ts c)
    {x} (hit : c.binds = some x) : d x ≠ 0 := by
  cases c with
  | vector => contradiction
  | control u =>
    cases u with
    | label y =>
      have eq : y = x := Option.some.inj hit
      subst y
      change ts = [(.name x,false),(.sym 58,false)] at form
      subst ts; exact a.tape.1.name.2
    | _ => contradiction

theorem Frame.finish (f : Frame d ns vs [] s entry rows ws) (fields : Pending d s tab [])
    (room : rows.length < 16384) :
    ∃ t, Run B.next_line s B.finish t ∧ Wire.Ready d tab rows entry ws t := by
  have pc := f.pc; unfold ptr at pc
  have stop : Dispatch.tag s = 0 := by simpa only [lines,List.flatMap_nil,List.length_nil,
      Nat.mul_zero,Nat.add_zero] using f.stop
  refine ⟨_,Dispatch.finish ⟨f.tape.1.code,by omega⟩ stop,f.pc,f.gap,f.cursor,f.split,f.total,
    f.code,f.records,?_⟩
  intro x hit
  have nz := f.known x hit
  exact ⟨(f.sym.bounds _ nz).1,by change s.mem (d x + 4) = _; simpa using fields x nz⟩

/-- Mixed body induction starts with the physical reservations, not at
an imaginary empty address zero. The strict bound checks the last LF too. -/
theorem walk (a : Frame d ns vs rs s entry rows ws) (form : NamedVector.Body ns vs rs ss)
    (safe : ∀ c ∈ ss, c.Safe) (nd : (NamedVector.labels ss).Nodup)
    (place : Placed tab rows.length ss) (fields : Pending d s tab (NamedVector.labels ss))
    (room : rows.length + NamedVector.size ss < 16384)
    (space : ws.length + (ss.flatMap Stmt.record).length ≤ 65536) :
    ∃ t, Run B.next_line s B.finish t ∧
      Wire.Ready d tab (rows ++ ss.flatMap Wire.stmt) entry (ws ++ ss.flatMap Stmt.record) t := by
  induction ss generalizing s rs rows ws with
  | nil =>
    cases rs with
    | cons => contradiction
    | nil => simpa using a.finish fields room
  | cons c ss ih =>
    cases rs with
    | nil => contradiction
    | cons ts rs =>
      obtain ⟨one,rest⟩ := form
      rw [NamedVector.size] at room
      rw [List.flatMap_cons,List.length_append] at space
      have here := a.input (by omega)
      have ok := (c.ok_iff a.sym.table.2.1).mpr (safe _ (List.mem_cons_self ..))
      have pc := a.pc; unfold ptr at pc
      obtain ⟨u,h⟩ := step here one ok (by omega)
        (fun x hit => fields.fresh x hit (binder_known here one hit))
      have last : u.regs R.pc < 75536 := by rw [h.pc]; omega
      have high : u.regs R.cursor ≤ 1500000 := by rw [h.cursor,a.cursor]; omega
      have a' := a.advance h last high
      have fields' := fields.advance nd a.sym
        (fun _ hit => (placed_head place hit).trans a.pc.symm) h last high
      have len : (rows ++ Wire.stmt c).length = rows.length + c.width := by
        rw [List.length_append,Wire.length_stmt]
      obtain ⟨t,path,out⟩ := ih a' rest (fun _ mem => safe _ (List.mem_cons_of_mem _ mem))
        (distinct_tail nd).1 (len.symm ▸ placed_tail place) fields'
        (by omega) (by rw [List.length_append]; omega)
      exact ⟨t,h.path.trans path,by simpa only [List.flatMap_cons,List.append_assoc] using out⟩

end FormLang.Stage2.RegisterGuest.Body
