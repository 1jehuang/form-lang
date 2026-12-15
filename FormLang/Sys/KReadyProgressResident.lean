import FormLang.Sys.KReadyProgressRounds
import FormLang.Sys.KResidentHistory

/-!
# Agreement with the serial resident oracle

A completed `KResident` transcript determines the masks, frame owners,
service count and final cursor. Every corresponding KReady execution agrees,
and there is one with just a single flag clear between hits and the next
call in each batch. This connects the model observations. It does not infer
from a byte capture that particular machine calls were physically executed.
-/
namespace FormLang.Sys.KReady.Progress
open Kernel KResident KServiceSession

variable {s u : State} {b : Batch} {bs : List Batch} {h : Header}
  {input output : Bytes} {es : List Entry} {rs : List Round} {stop : Nat}

private theorem played (s : State) (b : Batch) :
    (play s b).entries.map (fun e => e.frame.owner) = b.order s := by
  change (play s b).entries.map (Frame.owner ∘ Entry.frame) = _
  rw [← List.map_map,play_frames]
  simp [Batch.frames, Function.comp_def]

/-- The packet lookup occurs in the order of the actual returned owner
registers. No assumption that a service request computes successfully. -/
theorem drain_play {xs : List Call} {last : Call} (hi : s.cursor < 16)
    (run : Drain 16 64 s.cursor (maskFlag b.mask) xs last) :
    (b.frames s).map Frame.owner = xs.map Call.owner ∧
    (play s b).entries.map Entry.frame = xs.map (fun x =>
      ⟨x.owner, (b.packets.lookup x.owner).getD []⟩) ∧
    (play s b).entries.map (fun e => e.frame.owner) = xs.map Call.owner ∧
    (play s b).after.count = s.count + xs.length ∧
    last.output.mem CUR = rec (play s b).after.cursor ∧ (play s b).after.cursor < 16 := by
  have fin := run.finished hi
  have eq : xs.map Call.owner = b.order s := fin.ordered
  refine ⟨?_,?_,(played s b).trans eq.symm,?_,?_,?_⟩
  · simp [Batch.frames, Function.comp_def,eq]
  · rw [play_frames, Batch.frames, ← eq, List.map_map]; rfl
  · change s.count + (b.order s).length = _
    rw [← eq,List.length_map]
  · change last.output.mem CUR = rec ((b.order s).getLastD s.cursor)
    rw [List.getLastD_eq_getLast?]; exact fin.cursor
  · change (b.order s).getLastD s.cursor < 16
    rw [List.getLastD_eq_getLast?]; exact fin.valid

private theorem dialogue_order (d : Dialogue h s input output bs es u) :
    es.map (fun e => e.frame.owner) = (orders s.cursor (bs.map Batch.mask)).flatten ∧
    u.cursor = (bs.map Batch.mask).foldl nextStart s.cursor ∧
    ∀ m ∈ bs.map Batch.mask, BatchMask m := by
  induction d with
  | stop => exact ⟨rfl,rfl,by simp⟩
  | turn valid _ ih =>
    rw [List.map_append,played,ih.1,List.map_cons,orders,List.flatten_cons,List.foldl_cons]
    exact ⟨rfl,ih.2.1,List.forall_mem_cons.mpr ⟨⟨valid.nonempty,valid.maskFits⟩,ih.2.2⟩⟩

theorem session_order (session : Session input output h bs es u) :
    es.map (fun e => e.frame.owner) = (orders 15 (bs.map Batch.mask)).flatten ∧
    u.cursor = (bs.map Batch.mask).foldl nextStart 15 ∧
    ∀ m ∈ bs.map Batch.mask, BatchMask m := by
  cases session with | run _ d => exact dialogue_order d

private theorem selected {i : Nat} {ms : List Nat}
    (tr : Rounds (rec i) ms rs stop) (hi : i < 16) :
    ∀ x ∈ rs.flatMap Round.hits, x.Picks x.owner := by
  induction ms generalizing i rs with
  | nil => cases tr; simp
  | cons m ms ih =>
    cases tr with
    | cons _ frag miss tail =>
      have run : Drain 16 64 i (maskFlag m) _ _ := ⟨frag,miss⟩
      have fin := run.finished hi
      rw [fin.cursor] at tail
      rw [List.flatMap_cons,List.forall_mem_append]
      exact ⟨fin.picked,ih tail fin.valid⟩

/-- The captured sequence has one selected owner per entry, exactly one
extra call per batch, and the same final CUR as the scheduler. -/
structure Agreement (bs : List Batch) (es : List Entry) (u : State)
    (rs : List Round) (stop : Nat) : Prop where
  window : Window 16 64 (rec 15) (rs.flatMap Round.calls)
  picks : ∀ x ∈ rs.flatMap Round.hits, x.Picks x.owner
  owners : es.map (fun e => e.frame.owner) = (rs.flatMap Round.hits).map Call.owner
  cursor : stop = rec u.cursor
  count : (rs.flatMap Round.hits).length = u.count
  calls : (rs.flatMap Round.calls).length = u.count + bs.length
  probes : Progress.probes (rs.flatMap Round.hits) ≤ 16*bs.length
  instructions : (cost (rs.flatMap Round.calls)).get .instr =
    8*Progress.probes (rs.flatMap Round.hits) + 10*u.count + 135*bs.length

theorem session_matches (session : Session input output h bs es u)
    (tr : Rounds (rec 15) (bs.map Batch.mask) rs stop) : Agreement bs es u rs stop := by
  obtain ⟨order,cur,_⟩ := session_order session
  have rep := tr.report (by decide)
  have eq : es.map (fun e => e.frame.owner) = (rs.flatMap Round.hits).map Call.owner := by
    rw [order,← rep.order,List.map_flatMap]; rfl
  have count : (rs.flatMap Round.hits).length = u.count := by
    rw [session.history.numbers.1,Nat.zero_add,← List.length_map (f := Call.owner),← eq,
      List.length_map]
  exact ⟨tr.window,selected tr (by decide),eq,by rw [cur,rep.cursor],count,
    by rw [rep.calls,count,List.length_map],by simpa only [List.length_map] using rep.scans,
    by rw [rep.instructions,count,List.length_map]⟩

private theorem valid_invocation {N D ptr : Nat} {xs : List Call} {x : Call}
    (tr : Window N D ptr xs) (mem : x ∈ xs) : x.Valid N D := by
  induction tr with
  | nil => contradiction
  | cons ok _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | other
    · exact ok
    · exact ih other

private theorem picked_at {N D ptr k j : Nat} {calls hits : List Call}
    (tr : Window N D ptr calls) (included : hits ⊆ calls)
    (picked : ∀ x ∈ hits, x.Picks x.owner) (nth : (hits.map Call.owner)[k]? = some j) :
    ∃ x, hits[k]? = some x ∧ x.Valid N D ∧ x.Picks j ∧ x.output.mem CUR = rec j := by
  rw [List.getElem?_map,Option.map_eq_some_iff] at nth
  obtain ⟨x,hx,rfl⟩ := nth
  have mem := List.mem_of_getElem? hx
  have sel := picked x mem
  exact ⟨x,hx,valid_invocation tr (included mem),sel,sel.cur⟩

/-- The kth owner predicted by the cyclic sweep is the kth successful
invocation, with its full source/compiled run and the stored cursor. -/
theorem Drain.nth {N D i k j : Nat} {f : Nat → Nat} {xs : List Call} {last : Call}
    (run : Drain N D i f xs last) (hi : i < N) (nth : (order N i f)[k]? = some j) :
    ∃ x, xs[k]? = some x ∧ x.Valid N D ∧ x.Picks j ∧ x.output.mem CUR = Kernel.rec j := by
  have fin := run.finished hi
  exact picked_at run.1.window (fun _ hx => List.mem_append_left _ hx) fin.picked
    (by rw [fin.ordered]; exact nth)

/-- Each oracle entry, including a rejection, has a corresponding concrete
scheduler selection at that index after omitting the terminal misses. -/
theorem Agreement.nth (agree : Agreement bs es u rs stop) {k : Nat} {e : Entry}
    (nth : es[k]? = some e) :
    ∃ x, (rs.flatMap Round.hits)[k]? = some x ∧ x.Valid 16 64 ∧
      x.Picks e.frame.owner ∧ x.output.mem CUR = Kernel.rec e.frame.owner := by
  refine picked_at agree.window ?_ agree.picks ?_
  · intro x hx
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_append_left _ mem⟩
  · rw [← agree.owners,List.getElem?_map,nth]; rfl

/-- Construct actual KReady calls for every accepted bidirectional capture.
In particular this does not presuppose a separate scheduler fairness axiom. -/
theorem oracle_schedule (ok : oracle input = some output) :
    ∃ h bs es u rs, Session input output h bs es u ∧
      Rounds (rec 15) (bs.map Batch.mask) rs (rec u.cursor) ∧
      (∀ r ∈ rs, InPlace 64 r.hits r.last) ∧ Agreement bs es u rs (rec u.cursor) := by
  obtain ⟨h,bs,es,u,session⟩ := oracle_iff.mp ok
  obtain ⟨_,cur,legal⟩ := session_order session
  obtain ⟨rs,tr,localRuns⟩ := rounds_exist (show 15 < 16 by decide) legal
  rw [← cur] at tr
  exact ⟨h,bs,es,u,rs,session,tr,localRuns,session_matches session tr⟩

end FormLang.Sys.KReady.Progress
