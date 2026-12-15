import FormLang.Architecture.ServiceResidentOwner

namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs)
open Sys.KReady.Progress (Call Round Rounds Drain Invocation)
open Sys.Kernel (rec CUR)

/-- The first probe is the successor. Returning to the same owner takes a full lap. -/
def ringHit (prev owner : Nat) : Nat := 22 + 16 * (1 + (owner + 16 - prev - 1) % 16)

def ringHits : Nat → List Nat → Nat
  | _, [] => 0
  | prev, owner :: rest => ringHit prev owner + ringHits owner rest

/-- Count scheduler instructions before RET, not elapsed cycles. Each batch ends
in one full miss, which leaves the cursor unchanged. -/
def ringPrice (n : Nat) (es : List Entry) : Nat :=
  ringHits 15 (es.map fun e => e.frame.owner) + n * 278

example : ringPrice 0 [] = 0 := rfl
example : ringHits 15 [0, 15, 15] = 38 + 262 + 278 := rfl
example : ringHit 14 1 = 70 := rfl

private theorem hit_price {i : Nat} {flags : Nat → Nat} {c : Call}
    (a : Invocation 16 64 (rec i) flags c) (hi : i < 16) (yes : c.output.regs 20 = 1) :
    c.owner < 16 ∧ c.output.mem CUR = rec c.owner ∧
    ringHit i c.owner = 22 + 16 * c.probes := by
  rcases a.result hi with ⟨d,hd,_,hit,pick⟩ | ⟨_,_,idle⟩
  · rw [pick.owner, Call.hit_probes hit]
    refine ⟨Nat.mod_lt _ (by decide), pick.cur, ?_⟩
    unfold ringHit Sys.KReady.candidate
    omega
  · have := idle.1
    omega

/-- Leave an arbitrary suffix uncharged so the next batch can use the real cursor. -/
private theorem drain_price {i : Nat} {flags : Nat → Nat} {xs : List Call} {last : Call}
    (run : Drain 16 64 i flags xs last) (hi : i < 16) :
    ∃ j, j < 16 ∧ last.output.mem CUR = rec j ∧ ∀ tail : List Nat,
      Scheduler.cost (xs ++ [last]) + ringHits j tail =
        ringHits i (xs.map Call.owner ++ tail) + 278 := by
  induction xs generalizing i flags with
  | nil =>
    have fin := run.finished hi
    obtain ⟨frag,_⟩ := run
    cases frag with
    | stop a =>
      refine ⟨i,hi,by rw [fin.miss.2.2,a.cur],fun tail => ?_⟩
      simp only [List.nil_append,List.map_nil,Scheduler.cost_cons,Call.miss_probes fin.charged]
      rw [Nat.add_comm]
      rfl
  | cons c cs ih =>
    obtain ⟨frag,miss⟩ := run
    cases frag with
    | step a yes rest =>
      obtain ⟨valid,cur,price⟩ := hit_price a hi yes
      rw [cur] at rest
      obtain ⟨j,hj,ptr,eq⟩ := ih ⟨rest,miss⟩ valid
      refine ⟨j,hj,ptr,fun tail => ?_⟩
      rw [List.cons_append,Scheduler.cost_cons,Nat.add_assoc,eq,List.map_cons,
        List.cons_append,ringHits,price,← Nat.add_assoc (22 + 16 * c.probes)]

private theorem rounds_price {i stop : Nat} {ms : List Nat} {rs : List Round}
    (tr : Rounds (rec i) ms rs stop) (hi : i < 16) :
    Scheduler.cost (rs.flatMap Round.calls) =
      ringHits i ((rs.flatMap Round.hits).map Call.owner) + ms.length * 278 := by
  induction ms generalizing i rs with
  | nil => cases tr; rfl
  | cons m ms ih =>
    cases tr with
    | cons _ frag miss rest =>
      obtain ⟨j,hj,cur,eq⟩ := drain_price (i := i) ⟨frag,miss⟩ hi
      rw [cur] at rest
      rw [List.flatMap_cons,Scheduler.cost_append,ih rest hj,← Nat.add_assoc,Round.calls,
        eq,List.flatMap_cons,List.map_append,List.length_cons,Nat.succ_mul]
      omega

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Inputs} {input output : Bytes}
  {h : Header} {bs : List Batch} {es : List Entry} {u : State} {rs : List Round} {k : Nat}

/-- The chronological owners and batch count suffice, without packet or mask replay. -/
theorem Execution.ringPrice_exact (run : Execution ram x f input output h bs es u rs y k) :
    Scheduler.cost (rs.flatMap Round.calls) = ringPrice bs.length es := by
  rw [rounds_price run.rounds (by decide),List.length_map,ringPrice,run.agreement.owners]

#print axioms Execution.ringPrice_exact
end FormLang.Architecture.ServiceResident
