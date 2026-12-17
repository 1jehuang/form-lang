import FormLang.Stage2.ImportsGuestSafeStack
import FormLang.Stage2.ImportsGuestSafeFinish

/-! Push, visit and pop for the resolver. The two entry points to `visit`
share a single argument: the initial root has an indexing ticket, and a
child must have passed the two tag checks. No assumption that the DFS
succeeds or that all referenced files exist is needed. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {s : St} {xs : Tickets} {b : Bool} {fuel k e r : Nat}

theorem resume (a : Live xs k e r s) (saved : s.mem (s.regs R.sp+1) = r)
    (room : Room s (credit xs k e r)) (dec : credit xs k e r < fuel) (go : Next fuel) :
    Guard B.resume s := by
  have := a.top
  subst r
  exact .assign (by import_bounds) (.jump (.assign trivial (.label (go a room dec))))

theorem done (a : Live xs k e (s.regs R.p) s) (room : Room s (credit xs k e (s.regs R.p)))
    (go : Next (credit xs k e (s.regs R.p))) : Guard B.done s := by
  have top := a.top
  have size := a.node.2.1
  have cap := room.cap
  have high := room.high
  have bound := room.bound
  refine .assign (by import_bounds) (.store (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_))
  · exact fun _ => finish room.base (show s.regs R.requests ≤ 2636433 by omega)
      (show s.regs R.out ≤ 1835009 by omega)
  intro child
  have ne : s.regs R.sp ≠ 5002 := of_decide_eq_false child
  have marked := a.mark a.node
  obtain ⟨k',r,e',st,node,saved,text,eq⟩ := marked.stack.pop ne
  have dec : credit xs k' e' r < credit xs k e (s.regs R.p) := by unfold credit; omega
  exact .assign (by import_bounds) (.label (resume ⟨marked.db,st,node,
    show s.regs R.sp-2 ≤ 5128 by omega,text⟩ saved (room.cut (Nat.le_of_lt dec)) dec go))

private theorem markVisit (db : Heap b (s.regs R.limit) (s.regs R.heap) s.mem xs)
    (stack : Stack s.mem (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) k)
    (top : s.regs R.sp ≤ 5128) (node : Node (s.regs R.heap) (s.regs R.node))
    (stored : s.mem (s.regs R.sp) = s.regs R.node)
    (fresh : b = true ∨ s.mem (s.regs R.node+4) ≠ 1 ∧ s.mem (s.regs R.node+4) ≠ 2)
    (nz : s.mem (s.regs R.node+3) ≠ 0) (room : Room s (weight xs + k + 1))
    (dec : weight xs + k + 1 < fuel) (go : Next fuel) : Guard (B.visit.drop 1) s := by
  obtain ⟨ys,endp,text,len,marked⟩ := db.spend node fresh nz
  have floor := node.1
  have size := node.2.1
  have cap := room.cap
  let m := Isa.upd s.mem (s.regs R.node+4) 1
  have read : Reads s.mem m := by
    intro j hj; unfold InputCell at hj
    exact ite_eq_right (show j ≠ s.regs R.node+4 by omega)
  have st : Stack m (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) k := by
    refine stack.frame (Nat.le_refl _) read ?_
    exact fun j _ hi => ite_eq_right (show j ≠ s.regs R.node+4 by omega)
  have here : m (s.regs R.sp) = s.regs R.node :=
    (ite_eq_right (show s.regs R.sp ≠ s.regs R.node+4 by omega)).trans stored
  have ptr : m (s.regs R.node+3) = s.mem (s.regs R.node+3) :=
    ite_eq_right (show s.regs R.node+3 ≠ s.regs R.node+4 by omega)
  have live : Active ys k endp (m (s.regs R.node+3)) (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) m :=
    ⟨marked,st,by rw [here]; exact node,top,by rw [ptr]; exact text.frame read⟩
  have cost : credit ys k endp (m (s.regs R.node+3)) ≤ weight xs + k + 1 := by
    rw [ptr]; unfold credit due; split <;> omega
  exact .store (by import_bounds) (.assign (by import_bounds) (.label (.assign trivial
    (.label (go live (room.cut cost) (Nat.lt_of_le_of_lt cost dec))))))

theorem visit (db : Heap b (s.regs R.limit) (s.regs R.heap) s.mem xs)
    (stack : Stack s.mem (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) k)
    (top : s.regs R.sp ≤ 5128) (node : Node (s.regs R.heap) (s.regs R.node))
    (fresh : b = true ∨ s.mem (s.regs R.node+4) ≠ 1 ∧ s.mem (s.regs R.node+4) ≠ 2)
    (nz : s.mem (s.regs R.node+3) ≠ 0) (room : Room s (weight xs + k + 1))
    (dec : weight xs + k + 1 < fuel) (go : Next fuel) : Guard B.visit s := by
  have := stack.bounds.1
  have := node.1
  have ok : Scratch (s.regs R.sp) := .inl ⟨by omega,by omega⟩
  have st : Stack (Isa.upd s.mem (s.regs R.sp) (s.regs R.node)) (s.regs R.limit)
      (s.regs R.heap) (s.regs R.sp) k := by
    refine stack.frame (Nat.le_refl _) ok.read ?_
    exact fun _ _ hi => ite_eq_right (Nat.ne_of_lt hi)
  refine .store (by import_bounds) (markVisit (db.write ok) st top node (ite_eq_left rfl) ?_ ?_ room dec go)
  · change b = true ∨ Isa.upd s.mem (s.regs R.sp) (s.regs R.node) (s.regs R.node+4) ≠ 1 ∧
      Isa.upd s.mem (s.regs R.sp) (s.regs R.node) (s.regs R.node+4) ≠ 2
    rw [Isa.upd,ite_eq_right (by omega)]; exact fresh
  · change Isa.upd s.mem (s.regs R.sp) (s.regs R.node) (s.regs R.node+3) ≠ 0
    rw [Isa.upd,ite_eq_right (by omega)]; exact nz

end FormLang.Stage2.ImportsGuest.Safety
