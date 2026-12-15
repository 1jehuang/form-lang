import FormLang.Sys.KReadyProgressBatch

/-!
# Repeated resident batches

The actual setting has 16 owners and a shadow flag table at displacement 64.
A nonzero 16-bit mask supplies one pending item per set bit. Once a batch has
been drained, the caller may replace the flags for the next batch but must
retain the final CUR. Boot starts on owner 15, so owner 0 is probed first.
Counts below include exactly one terminal miss per batch. They exclude the
caller, service, device, acknowledgement, and time between invocations.
-/
namespace FormLang.Sys.KReady.Progress
open Isa Kernel

/-- The zero mask is a stop marker, not a batch. -/
def BatchMask (mask : Nat) := mask ≠ 0 ∧ mask < 2^16

def nextStart (i mask : Nat) := (maskOrder i mask).getLastD i

def orders : Nat → List Nat → List (List Nat)
  | _, [] => []
  | i, m :: ms => maskOrder i m :: orders (nextStart i m) ms

structure Round where
  hits : List Call
  last : Call

def Round.owners (r : Round) := r.hits.map Call.owner
def Round.calls (r : Round) := r.hits ++ [r.last]

/-- Both input and final cursor are raw pointers. The successor batch starts
from the last machine output, not the cursor predicted by `nextStart`. -/
inductive Rounds : Nat → List Nat → List Round → Nat → Prop where
  | nil {ptr} : Rounds ptr [] [] ptr
  | cons {ptr mask ms r rs stop} : BatchMask mask →
      Fragment 16 64 ptr (maskFlag mask) r.hits r.last → r.last.output.regs 20 = 0 →
      Rounds (r.last.output.mem CUR) ms rs stop → Rounds ptr (mask::ms) (r::rs) stop

variable {i m j stop ptr : Nat} {ms : List Nat} {rs : List Round} {r : Round}

theorem maskFlag_ne : maskFlag m j ≠ 0 ↔ m.testBit j = true := by
  rw [maskFlag, Nat.testBit, Nat.and_comm 1, bne_iff_ne]

theorem maskOrder_mem (hi : i < 16) :
    j ∈ maskOrder i m ↔ j < 16 ∧ m.testBit j = true := by
  rw [maskOrder, mem_order hi, maskFlag_ne]

/-- Reordering a batch from ascending input to cyclic delivery does not
lose, duplicate or invent an owner, even for a non-normalized start. -/
theorem maskOrder_perm (start mask : Nat) :
    (maskOrder start mask).Perm ((List.range 16).filter fun i => maskFlag mask i != 0) := by
  have same : candidate 16 start = candidate 16 (start % 16) := by
    funext k
    simp only [candidate, Nat.add_assoc, Nat.mod_add_mod]
  have lt : start % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold maskOrder order route
  rw [same]
  apply (List.perm_ext_iff_of_nodup (order_nodup lt (maskFlag mask))
    (List.filter_sublist.nodup List.nodup_range)).mpr
  intro j
  rw [mem_order lt, List.mem_filter, List.mem_range, bne_iff_ne]

theorem BatchMask.nonempty (valid : BatchMask m) (hi : i < 16) : maskOrder i m ≠ [] := by
  have member : m.log2 ∈ maskOrder i m := (maskOrder_mem hi).mpr
    ⟨(Nat.log2_lt valid.1).mpr valid.2, Nat.testBit_log2 valid.1⟩
  exact List.ne_nil_of_mem member

/-- Every set bit appears exactly once and determines a real machine selection.
The last cursor is precisely the fallback-last operation used by the resident. -/
theorem mask_drain (hi : i < 16) (valid : BatchMask m)
    (run : Drain 16 64 i (maskFlag m) r.hits r.last) :
    r.owners = maskOrder i m ∧ r.owners.Nodup ∧ r.hits ≠ [] ∧
    (∀ j, j < 16 ∧ m.testBit j = true ↔ ∃ x ∈ r.hits, x.Picks j) ∧
    r.last.output.mem CUR = rec (nextStart i m) ∧ nextStart i m < 16 ∧
    probes r.hits ≤ 16 ∧ r.last.probes = 16 ∧ r.last.cost = missCost 16 ∧
    (cost r.calls).get .instr = 8*probes r.hits + 10*r.hits.length + 135 := by
  have fin := run.finished hi
  have eq : r.owners = maskOrder i m := fin.ordered
  refine ⟨eq, by rw [eq]; exact order_nodup hi _, ?_, ?_, ?_, ?_,
    (run.1.bounds hi).scan, Call.miss_probes fin.charged,fin.charged,?_⟩
  · intro h
    exact valid.nonempty hi (by rw [← eq,Round.owners,h]; rfl)
  · intro j
    rw [← maskOrder_mem hi, ← eq, Round.owners, List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,fin.picked x hx⟩
    · rintro ⟨x,hx,pick⟩; exact ⟨x,hx,pick.owner⟩
  · rw [nextStart,List.getLastD_eq_getLast?]; exact fin.cursor
  · rw [nextStart,List.getLastD_eq_getLast?]; exact fin.valid
  · rw [Round.calls,(run.total hi).2]; rfl

private theorem join {N D : Nat} {f : Nat → Nat} {xs ys : List Call} {last : Call}
    (front : Fragment N D ptr f xs last) (tail : Window N D (last.output.mem CUR) ys) :
    Window N D ptr (xs ++ [last] ++ ys) := by
  induction front with
  | stop a => exact .cons a.ok a.cur tail
  | step a _ _ ih => exact .cons a.ok a.cur (ih tail)

theorem Rounds.window (tr : Rounds ptr ms rs stop) :
    Window 16 64 ptr (rs.flatMap Round.calls) := by
  induction tr with
  | nil => exact .nil
  | cons _ run _ _ ih => exact join run ih

/-- Sums over the actual calls, not estimates based on a per-call maximum. -/
structure Report (i : Nat) (ms : List Nat) (rs : List Round) (stop : Nat) : Prop where
  order : rs.map Round.owners = orders i ms
  cursor : stop = rec (ms.foldl nextStart i)
  rounds : rs.length = ms.length
  service : ms.length ≤ (rs.flatMap Round.hits).length
  calls : (rs.flatMap Round.calls).length = (rs.flatMap Round.hits).length + ms.length
  hits : (rs.flatMap Round.hits).length ≤ probes (rs.flatMap Round.hits)
  scans : probes (rs.flatMap Round.hits) ≤ 16*ms.length
  probesAll : probes (rs.flatMap Round.calls) = probes (rs.flatMap Round.hits) + 16*ms.length
  instructions : (cost (rs.flatMap Round.calls)).get .instr =
    8*probes (rs.flatMap Round.hits) + 10*(rs.flatMap Round.hits).length + 135*ms.length

theorem probes_append (xs ys : List Call) : probes (xs ++ ys) = probes xs + probes ys := by
  simp [probes]

private theorem report_cons (hi : i < 16) (valid : BatchMask m)
    (run : Drain 16 64 i (maskFlag m) r.hits r.last)
    (tail : Report (nextStart i m) ms rs stop) : Report i (m::ms) (r::rs) stop := by
  have bound := run.1.bounds hi
  obtain ⟨order,_,ne,_,_,_,_,_,_,instr⟩ := mask_drain hi valid run
  have total : probes r.calls = probes r.hits + 16 := (run.total hi).1
  have pos := List.length_pos_iff.mpr ne
  refine ⟨by rw [List.map_cons,order,tail.order,orders],tail.cursor,
    by simp only [List.length_cons,tail.rounds],?_,?_,?_,?_,?_,?_⟩
  · rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := tail.service; omega
  · simp only [List.flatMap_cons,List.length_append,List.length_cons,tail.calls]
    have len : r.calls.length = r.hits.length + 1 := by simp [Round.calls]
    omega
  · rw [List.flatMap_cons,List.length_append,probes_append]
    exact Nat.add_le_add bound.calls tail.hits
  · rw [List.flatMap_cons,probes_append,List.length_cons]
    have := bound.scan; have := tail.scans; omega
  · rw [List.flatMap_cons,List.flatMap_cons,probes_append,probes_append,total,
      tail.probesAll,List.length_cons]; omega
  · rw [List.flatMap_cons,List.flatMap_cons,cost_append,Cost.add_get,instr,
      tail.instructions,probes_append,List.length_append,List.length_cons]; omega

theorem Rounds.report (tr : Rounds (Kernel.rec i) ms rs stop) (hi : i < 16) :
    Report i ms rs stop := by
  induction ms generalizing i rs with
  | nil => cases tr; exact ⟨rfl,rfl,rfl,Nat.le_refl _,rfl,Nat.le_refl _,Nat.le_refl _,rfl,rfl⟩
  | cons m ms ih =>
    cases tr with
    | cons valid frag miss tail =>
      have run : Drain 16 64 i (maskFlag m) _ _ := ⟨frag,miss⟩
      have fin := run.finished hi
      rw [fin.cursor] at tail
      apply report_cons hi valid run
      rw [nextStart, List.getLastD_eq_getLast?]
      exact ih tail fin.valid

/-- Repeated boot-to-stop bound for any supplied sequence of completed
resident batches. A zero-mask stop incurs no extra call here. -/
theorem resident_progress (tr : Rounds (rec 15) ms rs stop) :
    Report 15 ms rs stop ∧ (rs.flatMap Round.calls).length ≤ 17*ms.length ∧
    probes (rs.flatMap Round.calls) ≤ 32*ms.length ∧
    (cost (rs.flatMap Round.calls)).get .instr ≤ 423*ms.length := by
  have rep := tr.report (by decide)
  have := rep.calls; have := rep.hits; have := rep.scans
  have := rep.probesAll; have := rep.instructions
  exact ⟨rep,by omega,by omega,by omega⟩

/-- Every legal sequence has a witness, with one flag clear and no other
state change between consecutive invocations within each batch. -/
theorem rounds_exist (hi : i < 16) (legal : ∀ m ∈ ms, BatchMask m) :
    ∃ rs, Rounds (rec i) ms rs (rec (ms.foldl nextStart i)) ∧
      ∀ r ∈ rs, InPlace 64 r.hits r.last := by
  induction ms generalizing i with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons m ms ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp legal
    obtain ⟨xs,last,run,_,clear⟩ := seed_drain hi (maskFlag m)
    have fin := run.finished hi
    have valid' : nextStart i m < 16 := by rw [nextStart,List.getLastD_eq_getLast?]; exact fin.valid
    obtain ⟨rs,tail,clears⟩ := ih valid' rest
    refine ⟨⟨xs,last⟩::rs,.cons valid run.1 run.2 ?_,List.forall_mem_cons.mpr ⟨clear,clears⟩⟩
    rw [List.foldl_cons]
    have cur : last.output.mem CUR = rec (nextStart i m) := by
      rw [nextStart,List.getLastD_eq_getLast?]; exact fin.cursor
    rw [cur]; exact tail

end FormLang.Sys.KReady.Progress
