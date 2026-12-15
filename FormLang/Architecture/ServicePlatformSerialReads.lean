import FormLang.Architecture.ServicePlatformDone

/-! Counts in the projected port log, not a guarantee of device delivery. -/
namespace FormLang.Architecture.ServicePlatformSerialReads
open BootSerialReturn (Event S Uart)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open Backend.X64StagedRun (wire)
open ServicePlatformFinal (Complete)

def polls (es : List Event) := (es.filter (fun e => decide (e = .rd 0x3fd))).length

theorem polls_append (a b : List Event) : polls (a ++ b) = polls a + polls b := by
  simp [polls]

private def inputs (es : List Event) := (es.filter fun e => match e with
  | .rd _ => true
  | .wr _ _ => false).length

def Counted (s : S) := inputs s.log = s.reads

private theorem serial {a : S} (h : Counted a) (lsr op k) :
    Counted (BootSerialReturn.exec lsr op k a) ∧
    ((BootSerialReturn.exec lsr op k a).log = a.log ∨
      ∃ e, (BootSerialReturn.exec lsr op k a).log = a.log ++ [e]) := by
  cases op <;> try exact ⟨h, Or.inl rfl⟩
  all_goals
    refine ⟨?_, Or.inr ⟨_,rfl⟩⟩
    simp [Counted, inputs, BootSerialReturn.exec] at h ⊢
    exact h

theorem row {lsr c a b n} (run : BootSerialReturn.Run lsr c a b n) :
    Counted a → Counted b := by
  induction run with
  | refl => exact id
  | step _ _ ih => exact fun h => ih (serial h _ _ _).1

private theorem single {lsr a b} (h : Counted a) (next : step lsr a = some b) :
    Counted b ∧ (b.log = a.log ∨ ∃ e, b.log = a.log ++ [e]) := by
  unfold step at next
  split at next <;> simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at next
  · obtain ⟨⟨op,k⟩,_,rfl⟩ := next
    exact serial h lsr op k
  · obtain ⟨_,_,⟨op,k⟩,_,rfl⟩ := next
    cases op <;> try exact ⟨h, Or.inl rfl⟩
    refine ⟨?_, Or.inr ⟨_,rfl⟩⟩
    simp [Counted, inputs, ServicePlatformDoneStep.act] at h ⊢
    exact h

private theorem path {lsr a b n} (run : Path lsr a b n) : Counted a → Counted b := by
  induction run with
  | refl => exact id
  | step next _ ih => exact fun h => ih (single h next).1

private theorem uart (es : List Event)
    (ok : ∀ e ∈ es, e = .rd 0x3fd ∨ ∃ v, e = .wr 0x3f8 v) :
    polls es = inputs es ∧ es.length = inputs es + (writes es).length := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have tail := ih fun x hx => ok x (List.mem_cons_of_mem _ hx)
    rcases ok e (by simp) with rfl | ⟨v,rfl⟩ <;>
      simp [polls, inputs, writes] at tail ⊢ <;> omega

variable {ram x scratch gf retire B lsr k j s last t r}
  {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}

theorem countedStart {r : ServicePlatformFinalRun.End} (left : Counted r.first)
    (right : Counted r.second) : Counted (ServicePlatformDoneLive.start r) := by
  change inputs (r.first.log ++ r.second.log) = r.first.reads + r.second.reads
  rw [← show inputs r.first.log = _ from left, ← show inputs r.second.log = _ from right]
  simp [inputs]

theorem shapeOfCounted (init : Counted (ServicePlatformDoneLive.start r)) {u : S}
    (d : ServicePlatformDone.Report p j r u) :
    ∃ v : S, Uart v ∧ u.log = v.log ++ [.wr 0xf4 16] ∧ writes v.log = wire ∧
      polls v.log = j ∧ v.log.length = j + 119 := by
  let n := ServicePlatformDone.fuel p j
  have pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 218) d.bounds.1
  obtain ⟨v,pre,post⟩ := ServicePlatformDoneCuts.split d.trace (n-1) (Nat.sub_le n 1)
  have ok := (d.before _ (Nat.sub_lt pos (by decide)) v pre).1
  rw [show ServicePlatformDone.fuel p j - (n-1) = 1 by change n - (n-1) = 1; omega] at post
  have next : step lsr v = some u := by
    cases post with
    | step next tail => cases tail; exact next
  obtain ⟨count,log⟩ := single (path pre init) next
  have event := d.event
  rcases log with same | ⟨e,log⟩
  · rw [same] at event
    have bad := ok _ (List.mem_of_getLast? event)
    simp at bad
  rw [log] at event
  simp at event
  subst e
  have wr := d.written
  rw [log] at wr
  simp [writes] at wr
  have rd : inputs v.log = j := by
    have eq := count.trans d.reads
    rw [log] at eq
    simpa [inputs] using eq
  obtain ⟨poll,len⟩ := uart v.log ok
  refine ⟨v,ok,log,wr,poll.trans rd,?_⟩
  rw [len,rd,show writes v.log = wire from wr]
  exact congrArg (j + ·) (Backend.X64.Receipt.wire_length _ _)

theorem shape (h : Complete ram x scratch gf retire p k j s last t r) {u : S}
    (d : ServicePlatformDone.Report p j r u) :
    ∃ v : S, Uart v ∧ u.log = v.log ++ [.wr 0xf4 16] ∧ writes v.log = wire ∧
      polls v.log = j ∧ v.log.length = j + 119 := by
  apply shapeOfCounted _ d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,b,_⟩ := h.chain
  exact countedStart (row a.report.run rfl) (row b.report.run rfl)

theorem total (h : Complete ram x scratch gf retire p k j s last t r) {u : S}
    (d : ServicePlatformDone.Report p j r u) : polls u.log = j ∧ u.log.length = j + 120 := by
  obtain ⟨v,_,log,_,rd,len⟩ := shape h d
  rw [log,polls_append,rd,List.length_append,len]
  exact ⟨rfl,rfl⟩

#print axioms shapeOfCounted
#print axioms polls_append
#print axioms shape
#print axioms total
end FormLang.Architecture.ServicePlatformSerialReads
