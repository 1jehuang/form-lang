import FormLang.Stage2.ProofBudgetCut

/-!
# The prefix of a completed driver at a smaller audit limit

The verified, returning *physical* execution with bounded, monitored
guest bodies implies the sparse audit. For a smaller limit, use agreement
only through the first gap. Retain the original event list and CPU at
every earlier occurrence, including the prefix immediately before CALL.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open HostPort (Window Deep Request push Stack Mapped)
open HostPort.Invoke (Start invocation same_env)
open HostedProof (Event Guest GuestCommand)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (audit ports Return Problem reachedSlots)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}
open ProofDriver.Budget (clear invoke invoke_count)
open HostedProof (St Clean Dispatch)
open LinuxSeed (address imageBase)
variable {pc dst : Nat} {x y : State} {regs0 : Registers} {a : St}
  {h dirty : RAM} {es pre rest : List Event} {p : ProofSource.Plan} {files : Files}
  {snap : TermQuote.Snapshot}
open ProofDriver.Budget (Before reached_at problem_iff invoke_iff clear_iff slot_clear Incomplete)
variable {i more : Nat} {caller : State}
open ProofDriver.Budget (reachedCounts)
variable {tr : ProofDriver.Trace}

/-- The body of each actual guest has already supplied the return and
the arithmetic evidence. No premise on the reply value or audit. -/
theorem Direct.passed (direct : Direct seed w fuel x h a es tr y)
    (ok : LinuxSeed.verify seed = true) : audit seed fuel h = true := by
  rw [← Bool.not_eq_false,← ProofDriver.Budget.incomplete_iff ok]
  intro bad
  obtain ⟨_,_,_,_,pos,guest,staged,_,gap,_⟩ := direct.observed.toVisit.first_gap ok bad
  obtain ⟨r,⟨_,_,_,_,_,_,d,_,_,_,run,_⟩,bound,pass⟩ := direct.physical_at pos guest
  obtain ⟨b,ret,_,_,same⟩ := guest_to_return run.request run.launched staged bound run.interior
  have eq : invocation d r.start r.initial r.count r.final = r := by
    unfold invocation; rw [← run.window]
  rw [eq] at same
  exact Bool.false_ne_true (((problem_iff ok).mp gap).symm.trans
    (clear_iff.mpr ⟨b,(invoke_iff ok).mpr ret,same.symm.trans pass⟩))

private def AlignedAt (seed : Bytes) (fuel : Nat) (h : RAM) (pre : List Event) : Prop :=
  ∀ {i : Nat} {e}, (guestEvents pre)[i]? = some e → ∃ m b,
    (reachedSlots seed fuel h)[i]? = some (e.command,m) ∧ invoke seed fuel e.command m = some b ∧
    Dispatch e.command m (LinuxExec.view b.window b.final).mem e

private theorem shrink {history : List Event} (ok : LinuxSeed.verify seed = true)
    (path : Thread seed w more history pc x dst y es) (sub : es ⊆ pre)
    (aligned : AlignedAt seed fuel h pre) : Thread seed w fuel history pc x dst y es := by
  induction path with
  | silent steps => exact .silent steps
  | cons steps act body _ ih =>
    refine .cons steps act ?_ (ih (fun _ hit => sub (.tail _ hit)))
    cases body with
    | reset cmd watch ran => exact .reset cmd watch ran
    | print cmd ran => exact .print cmd ran
    | invoke guest ran _ clean =>
      have mem : _ ∈ guestEvents pre := List.mem_filter.mpr ⟨sub (.head _),decide_eq_true guest⟩
      obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_,_,_,eval,disp⟩ := aligned hit
      refine .invoke guest ran ?_ clean
      rw [invoke_count ok guest ran.nested ran.fresh disp.input eval]
      exact ((invoke_iff ok).mp eval).count

theorem CountOrder.earlier (order : CountOrder seed w more x h es y) (ok : LinuxSeed.verify seed = true)
    (input : ProofDriver.Input h p.emit) (le : fuel ≤ more) (part : List.IsPrefix pre es)
    (prior : Before seed fuel (guestEvents pre).length (reachedSlots seed fuel h))
    (run : Thread seed w more [] pc x dst z pre) : Earlier seed w fuel h pc x dst z pre := by
  suffices align : AlignedAt seed fuel h pre from
    Earlier.of_rank ok (shrink ok run (List.Subset.refl _) align) align
  intro i e hit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨tail,rfl⟩ := part
  have app : guestEvents (pre ++ tail) = guestEvents pre ++ guestEvents tail := List.filter_append ..
  have full : (guestEvents (pre ++ tail))[i]? = some e := by
    rw [app,List.getElem?_append_left lt,hit]
  obtain ⟨_,_,_,_,_,_,_,_,_,slot,ran,obs,_⟩ := order.get full
  obtain ⟨_,_,short,test⟩ := prior i lt
  have same := reached_at (i := i) ok input le (fun k h => prior k (Nat.lt_trans h lt))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((same.trans short).symm.trans slot))
  obtain ⟨_,small,_⟩ := clear_iff.mp test
  have ret := (invoke_iff ok).mp small
  have next := (invoke_iff ok).mpr (show Return seed more _ _ _ from
    {ret with count := Nat.le_trans ret.count le})
  cases Option.some.inj (next.symm.trans ran)
  exact ⟨_,_,short,small,obs⟩

end FormLang.Stage2.ProofGate.Port
