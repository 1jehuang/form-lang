import FormLang.Architecture.ServiceResidentMeterMax
import FormLang.Architecture.ServiceResidentCallsPaid
import FormLang.Architecture.ServiceResidentTrafficBytes
import FormLang.Sys.KResidentOffer

namespace FormLang.Architecture.ServiceResident
open Sys.KResident Sys.KService Sys.KServiceSession
open ServiceResidentCalls (Paid work work_iff)
open ServiceResidentWitnessElf.Traffic

private def request (i : Nat) : Request := ⟨i,0,255,peakCode,false⟩
private def hdr : Header := ⟨1,65535,(owners 65535).map fun i => (i,⟨0,256⟩)⟩
private def batch : Batch :=
  ⟨65535,(owners 65535).map fun i => (i,Wire.encode (request i))⟩

private theorem width : (owners 65535).length = 16 := by decide +kernel

private theorem packet_size (i : Nat) : (Wire.encode (request i)).length = 268 := by
  change peakCode.length + 12 = 268
  rw [peak_length]

private theorem header_ok : hdr.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [hdr, Function.comp_def]
  · simp [hdr, fits]

private theorem valid : batch.Valid hdr hdr.start := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simp [batch, Function.comp_def]
  · simp [batch, packet_size]
  · have len : (batch.order hdr.start).length = 16 :=
      (Sys.KReady.Progress.maskOrder_perm hdr.start.cursor 65535).length_eq.trans width
    rw [len]; decide

private theorem funded {i : Nat} {ids : List Nat} (mem : i ∈ ids) :
    bank (ids.map fun j => (j,⟨0,256⟩)) i = ⟨0,256⟩ := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : i = j
    · subst j; simp [bank]
    · simpa [bank, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using
        ih ((List.mem_cons.mp mem).resolve_left eq)

/-- With distinct owners, every initially paid frame stays paid until its turn. -/
private theorem jobs {n s es m u} (tr : History n s es m u)
    (unique : ((es.map Entry.frame).map Frame.owner).Nodup)
    (paid : ∀ f ∈ es.map Entry.frame, Paid s f (request f.owner)) :
    es.filterMap work = (es.map Entry.frame).map (fun f => request f.owner) := by
  induction tr with
  | nil => rfl
  | @cons n s f r t es m u step _ ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp paid
    have hit : work ⟨f,n+1,r,t f.owner⟩ = some (request f.owner) := (work_iff step).mpr head
    rw [List.filterMap_cons, hit, List.map_cons, List.map_cons]
    apply congrArg (List.cons (request f.owner))
    apply ih rest
    intro g mem
    have ne : g.owner ≠ f.owner := fun eq => fresh (List.mem_map.mpr ⟨g,mem,eq⟩)
    have unchanged := congrArg (fun x : Response × Bank => x.2 g.owner) (step.valid head.1)
    change t g.owner = _ at unchanged
    simp only [applyOne, request, ne, ite_false] at unchanged
    exact ⟨(tail g mem).1, by rw [unchanged]; exact (tail g mem).2⟩

private theorem projection {es : List Entry} {m u}
    (tr : History 0 (bank hdr.accounts) es m u)
    (perm : (es.map Entry.frame).Perm batch.submitted) :
    es.filterMap work = (es.map Entry.frame).map (fun f => request f.owner) := by
  apply jobs tr
  · apply (perm.map Frame.owner).nodup_iff.mpr
    have uniq : (owners 65535).Nodup := List.filter_sublist.nodup List.nodup_range
    simpa [batch, Batch.submitted, Function.comp_def] using uniq
  · intro f mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show f ∈ (owners 65535).map (fun i => frame (request i)) by
      simpa only [batch, Batch.submitted, List.map_map, Function.comp_def, frame, request] using
        perm.mem_iff.mp mem)
    change Paid _ _ (request i)
    refine ⟨Wire.decode_encode _ ⟨by change 0 < 2^64; decide, Nat.le_of_eq peak_length⟩, ?_⟩
    change Sys.KTrace.admit (bank hdr.accounts i) (request i) = true
    rw [hdr, funded hi]
    simp [Sys.KTrace.admit, request, peak_length]

/-- A single full round jointly attains peak traffic and sixteen peak jobs. -/
theorem peak_session : ∃ input output h b es u, Session input output h [b] es u ∧
    h.accounts.length = 16 ∧ b.mask = 65535 ∧ es.length = 16 ∧
    (es.filterMap work).length = 16 ∧
    (∀ q ∈ es.filterMap work, q.input = 255 ∧ q.code = peakCode) ∧
    input.length + output.length = 5466 := by
  have run := Session.run header_ok (.turn valid (.stop _))
  rw [List.append_nil] at run
  have proj := projection run.history valid.permutation
  have accounts : hdr.accounts.length = 16 := by simp only [hdr, List.length_map, width]
  have packets : batch.packets.length = 16 := by simp only [batch, List.length_map, width]
  have bill := batch_exact valid
  have len := bill.entries.trans packets
  have tight := bill.tight.mpr ⟨packets, by simp [batch, packet_size]⟩
  refine ⟨_, _, _, _, _, _, run, accounts, rfl, len, ?_, ?_, ?_⟩
  · rw [proj, List.length_map, List.length_map, len]
  · rw [proj]
    intro q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl,rfl⟩
  · rw [(session_exact run).both, accounts, List.map_cons, List.sum_cons, tight]
    rfl

#print axioms peak_session
end FormLang.Architecture.ServiceResident
