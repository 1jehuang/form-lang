import FormLang.Stage2.RegisterGuestEmitRows

/-! From `finish` to `halt`, including all late failures. The count is
always the original row count, even if a label lookup fails later. The
output budget applies to the text, not to the preceding vector records. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa SelfHost SelfHost.Stage1
open NamedControl (ptr)
open Wire (Row)

variable {s t : St} {d : Dict} {tab addr : NamedControl.Table} {entry : Nat}
  {ws : List Nat} {rs : List Row}

private structure Prepared (d : Dict) (tab : NamedControl.Table) (rs : List Row)
    (ws : List Nat) (s : St) : Prop extends Snapshot d tab rs.length 0 [] rs s where
  cursor : s.regs R.cursor = 1048576 + ws.length
  count : s.regs R.count = rs.length
  total : s.mem 524287 = 0
  records : At s.mem 1048576 ws

private theorem prepare (h : Wire.Ready d tab rs entry ws s) (body : rs.length ≠ entry)
    (small : rs.length < 16384) : ∃ t, Run B.finish s B.header t ∧ Prepared d tab rs ws t := by
  have ne : s.regs R.pc ≠ s.regs R.gap := by rw [h.pc,h.gap]; unfold ptr; omega
  obtain ⟨t,run,post⟩ := tables h.pc ne
  have high (i : Nat) (hi : 524285 ≤ i) : t.mem i = s.mem i :=
    post.same i (.inr (by omega)) (.inr (by unfold ptr; omega))
  refine ⟨t,run,⟨small,Nat.zero_add _,rfl,post.pc,post.index,post.powers,?_,At_nil _ _,?_⟩,
    post.cursor.trans h.cursor,post.count,(high _ (by decide)).trans h.total,
    At_frame h.records fun i lo _ => high i (by omega)⟩
  · intro x mem
    obtain ⟨tag,val⟩ := h.labels x mem
    exact ⟨tag,(high _ (by omega)).trans val⟩
  · apply At_frame h.rows
    intro i lo hi
    rw [Wire.length_words] at hi
    exact post.same i (.inr (by omega)) (.inl (by omega))

private def mark (s : St) : St :=
  let a := store s 524285 (s.regs R.cursor - 1048576)
  let b := setReg a R.start (s.regs R.cursor + 131072)
  let c := setReg (store b (s.regs R.cursor) 65) R.cursor (s.regs R.cursor+1)
  setReg (setReg (setReg c R.val (s.regs R.count)) R.p 10000) R.field 9999

private theorem mark_mem (s : St) (a : Nat) :
    (mark s).mem a = if a = s.regs R.cursor then 65 else
      if a = 524285 then s.regs R.cursor - 1048576 else s.mem a := rfl

private theorem headerStep (h : Prepared d tab rs ws s) (room : ws.length ≤ 65536) :
    Run B.header s B.space (mark s) ∧ Live ws [65] (mark s) ∧
      Snapshot d tab rs.length 0 [] rs (mark s) := by
  have path : Run B.header s B.space (mark s) := Run.store (Run.assign (Run.store
    (Run.assign (Run.assign (Run.assign (Run.assign (Run.jump (l := .space) Run.refl)))))))
  have cur := h.cursor
  have same (a : Nat) (x : a ≠ s.regs R.cursor) (y : a ≠ 524285) : (mark s).mem a = s.mem a := by
    rw [mark_mem,ite_eq_right x,ite_eq_right y]
  refine ⟨path,⟨⟨?_,?_,?_,?_,room,by decide⟩,(same _ (by omega) (by decide)).trans h.total⟩,
    h.toSnapshot.frame rfl (fun i away => same i (by omega) (by omega))⟩
  · rw [mark_mem,ite_eq_right (by omega),ite_eq_left rfl]; omega
  · change s.regs R.cursor + 1 = _
    rw [List.length_append,List.length_singleton,cur,Nat.add_assoc]
  · exact congrArg (·+131072) cur
  · rw [At_append,← cur,At_cons]
    refine ⟨At_frame h.records (fun i lo hi => same i (by omega) (by omega)),?_,At_nil _ _⟩
    rw [mark_mem,ite_eq_left rfl]

/-- The bytes attempted before the first missing label, before truncation.
The full code count is printed even when some rows will not be visited. -/
def requested (tab addr : NamedControl.Table) (rs : List Row) :=
  header rs.length ++ (Wire.linked tab addr 0 rs).flatMap row

theorem requested_eq (complete : Wire.Complete tab rs) (addr : NamedControl.Table) :
    requested tab addr rs = NamedScalar.sysA (Wire.render addr 0 rs) := by
  have len (k : Nat) : (Wire.render addr k rs).length = rs.length := by
    clear complete
    induction rs generalizing k <;> simp [Wire.render, *]
  rw [requested,complete.linked_eq,sysA_eq,len]

/-- The sole early rejection from this cut performs no writes. -/
theorem noBody (h : Wire.Ready d tab rs entry ws s) (eq : rs.length = entry) :
    Run B.finish s B.halt s ∧ s.mem 524285 = 0 ∧ s.mem 524287 = 0 :=
  ⟨empty (by rw [h.pc,h.gap,eq]),h.split,h.total⟩

/-- Generic source path for a nonempty body. `Sound` is a static fact
about the unresolved rows, not a path or an output-buffer assumption. -/
theorem finish (h : Wire.Ready d tab rs entry ws s) (body : rs.length ≠ entry)
    (small : rs.length < 16384) (room : ws.length ≤ 65536)
    (sound : Wire.Sound tab addr rs.length 0 rs) :
    ∃ t, Run B.finish s B.halt t ∧ Result ws (requested tab addr rs)
      (Wire.linked tab addr 0 rs) (Wire.Complete tab rs) t := by
  obtain ⟨u,path,prep⟩ := prepare h body small
  obtain ⟨enter,live,snap⟩ := headerStep prep room
  have low := live.bounds.1
  have val : (mark u).regs R.val = rs.length := prep.count
  cases count snap.powers (by omega) val (by omega) rfl with
  | done v fit emit out p =>
    obtain ⟨t,run,res⟩ := rows (snap.write live out) p (live.grow out fit) sound
    exact ⟨t,path.trans (enter.trans (emit.trans run)),res⟩
  | full v over emit out =>
    obtain ⟨long,partialOut⟩ := live.overflow out over ((Wire.linked tab addr 0 rs).flatMap row)
    exact ⟨v,path.trans (enter.trans emit),.failure (.inr long) partialOut⟩

/-- On complete inputs the guest prints the canonical Sys block, or the
exact first 131072 bytes on overflow. -/
theorem linked (h : Wire.Ready d tab rs entry ws s) (body : rs.length ≠ entry)
    (small : rs.length < 16384) (room : ws.length ≤ 65536)
    (sound : Wire.Sound tab addr rs.length 0 rs) (complete : Wire.Complete tab rs) :
    ∃ t, Run B.finish s B.halt t ∧ Result ws (NamedScalar.sysA (Wire.render addr 0 rs))
      (Wire.render addr 0 rs) (Wire.Complete tab rs) t := by
  obtain ⟨t,run,out⟩ := finish h body small room sound
  rw [requested_eq complete,complete.linked_eq] at out
  exact ⟨t,run,out⟩

end FormLang.Stage2.RegisterGuest.Emit
