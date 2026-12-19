import FormLang.Stage2.HostedProofReportScan

/-! A returning command 2 preserves RAM *after* the caller writes both
arguments and the command. Track these writes across successive prints.
Each name uses its own original address, not a copy in the guest window. -/
namespace FormLang.Stage2.HostedProof.Report
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h m u v : RAM} {a n kind : Nat} {s : St} {name : Cells} {ns : List Cells}

private def Apart (m u : RAM) : Prop := ∀ i, i < 9996 ∨ 9999 < i → u i = m i

private theorem Apart.trans (p : Apart m u) (q : Apart u v) : Apart m v :=
  fun i off => (q i off).trans (p i off)

private theorem Apart.results (p : Apart m u) : SameResults m u := by
  intro i hi
  unfold ResultCell at hi
  exact p i (.inr (by omega))

private theorem Apart.data (p : Apart m u) (lo : 9999 < a) (bytes : At m a name) :
    At u a name := At_frame bytes (fun i low _ => p i (.inr (Nat.lt_of_lt_of_le lo low)))

private theorem Apart.next (p : Apart s.mem u) (ready : Next h a n s) (len : Nat) :
    Next h a n (advanced s u len) := by
  have regs := ready.regs
  refine ⟨ready.keep.transport ?_,ready.clear.transport ?_,
    ⟨regs.checked,regs.base,regs.end,regs.image,regs.size,regs.budget⟩,ready.job⟩
  · intro i hi
    unfold Protected at hi
    exact p i (by omega)
  · intro i hi
    exact p i (by omega)

private def request (m : RAM) (a len : Nat) : Event :=
  let before := Isa.upd (Isa.upd (Isa.upd m 9996 a) 9997 len) 9999 2
  ⟨2,before,before⟩

private theorem requested (m : RAM) (a len : Nat) : Apart m (request m a len).after := by
  intro i hi
  change Isa.upd (Isa.upd (Isa.upd m 9996 a) 9997 len) 9999 2 i = m i
  rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]

private theorem prints {len : Nat} (lo : 9999 < a) (bytes : At m a name) (size : len = name.length) :
    Print a name (request m a len) :=
  ⟨rfl,rfl,size,(requested m a len).data lo bytes,rfl⟩

private theorem suffix_size (tag : 3 ≤ kind ∧ kind ≤ 5) :
    kind + 6 = ([32,98,121,32] ++ suffix kind).length := by
  have cases : kind = 3 ∨ kind = 4 ∨ kind = 5 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

private theorem print_run (s : St) (len : Nat) (ok : s.mem 12006 = 0)
    (bound : s.regs R.kind + 6 < 2^64) :
    let p := request s.mem 12100 8
    let q := request p.after (s.regs R.p) (s.regs R.p + len - s.regs R.p)
    let r := request q.after 12108 (s.regs R.kind + 6)
    Run B.found (scanned s len) B.next_name (serve (scanned s len) r.after) [p,q,r] := by
  refine Run.yes (l := .print) (decide_eq_true ok) ⟨trivial,show 12006 < 33554432 by decide⟩ trivial ?_
  refine Run.store (show 9996 ≠ 9999 by decide) trivial trivial (show 9996 < 33554432 by decide) ?_
  refine Run.store (show 9997 ≠ 9999 by decide) trivial trivial (show 9997 < 33554432 by decide) ?_
  refine Run.port rfl _ trivial trivial ?_
  refine Run.store (show 9996 ≠ 9999 by decide) trivial trivial (show 9996 < 33554432 by decide) ?_
  refine Run.store (show 9997 ≠ 9999 by decide) trivial ⟨trivial,trivial⟩ (show 9997 < 33554432 by decide) ?_
  refine Run.port rfl _ trivial trivial ?_
  refine Run.store (show 9996 ≠ 9999 by decide) trivial trivial (show 9996 < 33554432 by decide) ?_
  refine Run.store (show 9997 ≠ 9999 by decide) trivial ⟨trivial,trivial,bound⟩ (show 9997 < 33554432 by decide) ?_
  exact Run.port rfl _ trivial trivial (Run.label Run.refl)

private theorem line (cur : Cursor s (name :: ns)) (ok : s.mem 12006 = 0)
    (keep : Keep h s.mem) (reg : s.regs R.kind = kind) (tag : 3 ≤ kind ∧ kind ≤ 5)
    (ending : At s.mem 12112 (suffix kind)) :
    ∃ p q r, Run B.report_name s B.next_name (serve (scanned s name.length) r.after) [p,q,r] ∧
      Print 12100 [99,104,101,99,107,101,100,32] p ∧ Print (s.regs R.p) name q ∧
      Print 12108 ([32,98,121,32] ++ suffix kind) r ∧ Apart s.mem r.after := by
  obtain ⟨scan,bytes⟩ := cur.scan
  have run := print_run s name.length ok (by omega)
  dsimp only at run
  rw [Nat.add_sub_cancel_left,reg] at run
  have fixed : At s.mem 12100 ([99,104,101,99,107,101,100,32] ++ [32,98,121,32]) := keep.fixed
  obtain ⟨first,byWord⟩ := At_append.mp fixed
  have last : At s.mem 12108 ([32,98,121,32] ++ suffix kind) := At_append.mpr ⟨byWord,ending⟩
  have left := requested s.mem 12100 8
  have middle := left.trans (requested _ (s.regs R.p) name.length)
  exact ⟨_,_,_,Run.silentThen scan run,prints (by decide) first rfl,
    prints cur.lo (left.data cur.lo bytes) rfl,
    prints (by decide) (middle.data (by decide) last) (suffix_size tag),
    middle.trans (requested _ 12108 (kind+6))⟩

/-- All port events for a non-silent accepted job, from first through
last name. `Next` is threaded independently of the cursor, so a print
cannot disturb a later job or the accumulated count. -/
theorem printNames (cur : Cursor s ns) (ne : ns ≠ []) (ready : Next h a n s)
    (ok : s.mem 12006 = 0) (reg : s.regs R.kind = kind) (tag : 3 ≤ kind ∧ kind ≤ 5)
    (ending : At s.mem 12112 (suffix kind)) :
    ∃ t es, Run B.report_name s B.next_job t es ∧ Printed kind (s.regs R.p) ns es ∧
      Next h a n t ∧ SameResults s.mem t.mem := by
  induction ns generalizing s with
  | nil => exact (ne rfl).elim
  | cons name ns ih =>
    obtain ⟨p,q,r,run,hp,hq,hr,same⟩ := line cur ok ready.keep reg tag ending
    have zero : r.after 12006 = 0 := (same 12006 (by decide)).trans ok
    have next := same.next ready name.length
    cases ns with
    | nil =>
      have finish := cur.finish r.after
      rw [ite_eq_left zero] at finish
      exact ⟨_,_,Run.thenSilent run finish,.cons hp hq hr .nil,next,same.results⟩
    | cons name' rest =>
      obtain ⟨more,cursor⟩ := cur.more (m := r.after) (fun i hi => same i (.inr hi))
      obtain ⟨t,es,path,printed,post,restSame⟩ := ih cursor (by simp) next zero reg (same.data (by decide) ending)
      exact ⟨t,p :: q :: r :: es,Run.trans run (Run.silentThen more path),.cons hp hq hr printed,post,
        same.results.trans restSame⟩

end FormLang.Stage2.HostedProof.Report
