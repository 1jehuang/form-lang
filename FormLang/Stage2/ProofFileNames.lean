import FormLang.Stage2.ProofFileEffects

/-!
# Resolve the path and payload at the actual instruction

The bounded C-string observation is taken from virtual byte pointers on
this launch's translation, with no contiguous physical RAM hypothesis.
Termination and exact lengths are proved from the caller, not an OS
assumption. Unused trailing argument registers may contain stale pointers.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts key)
open HostFile (Directory)
open Install (Device)
open HostPort (Window view)
open LinuxExec (State returnIP)
open LinuxSeed (hostWords address imageBase)
open ProofGate.FileSlot (service impl Native Body)
variable {seed bs : Bytes} {w : Window} {x y z : State} {pc dst site exit n : Nat}
  {a : Parts} {d : Directory} {f : Device} {m : Mem} {rd : ReadReplies} {wr : WriteReplies}
  {t : St} {es hist pre tail : List Event} {e : Event}
variable {row : Row} {rs before after : List Row} {s : Exchange}

variable {i : Nat}

theorem span_eq (bound : i+(n+7)/8 ≤ hostWords) :
    span w x (LinuxPort.addr i) n = bytes (view w x).mem i n := by
  have loaded := physicalByte_eq_bytes (w := w) (ram := x.mem)
    (m := (view w x).mem) (fun _ _ => rfl) bound
  rw [span,LinuxPort.addr,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  apply List.ext_getElem (by rw [List.length_map,List.length_range,bytes_length])
  intro j hj hk
  rw [List.getElem_map,List.getElem_range]
  exact loaded j (by rwa [bytes_length] at hk)

/-- Stop at the proved terminator. The bytes following it, even if present
in a scratch word, play no role in the name. -/
theorem nameAt_eq (bound : i+512 ≤ hostWords) (short : bs.length+1 ≤ 4096) (clean : 0 ∉ bs)
    (words : bytes (view w x).mem i (bs.length+1) = bs ++ [0]) :
    nameAt w x (LinuxPort.addr i) = key bs := by
  have pre : (span w x (LinuxPort.addr i) 4096).take (bs.length+1) = bs ++ [0] := by
    rw [← words,← span_eq (by omega : i+(bs.length+1+7)/8 ≤ hostWords),span,span,
      ← List.map_take,List.take_range,Nat.min_eq_left short]
  unfold nameAt
  rw [← List.take_append_drop (bs.length+1) (span w x (LinuxPort.addr i) 4096),pre,
    List.append_assoc,List.takeWhile_append_of_pos (by
      intro c hit
      exact bne_iff_ne.mpr (by rintro rfl; contradiction))]
  simp

namespace Publication
variable (pub : Publication seed w x m rd wr t rs y a bs)
include pub

theorem live_buffers (hit : row ∈ rs) (raw : row.syscall = some s) :
    nameAt w s.input (LinuxPort.addr 51000) = key a.parent ∧
    nameAt w s.input (LinuxPort.addr 52000) = target a ∧
    span w s.input (LinuxPort.addr 10000000) bs.length = bs ∧
    (Write.UsesStage row.event → nameAt w s.input (LinuxPort.addr 53000) = stage a wr) := by
  have live := pub.observed hit raw
  have b := live.buffers pub.native.post (List.mem_map_of_mem hit) pub.prepare
  obtain ⟨_,parent,name,_,lp,ln⟩ := (HostPath.prepare_exact.mp pub.prepare).path.packed_bounds
  refine ⟨nameAt_eq (by decide) lp parent b.parent,
    nameAt_eq (by decide) (Nat.le_trans ln (by decide)) name b.destination,?_,?_⟩
  · rw [span_eq (by have := pub.cap; unfold hostWords; omega)]
    exact b.payload
  intro useName
  have ok := HostPath.stageName_safe a.name
    (random := bytes wr.opening.random.words 55000 16) (bytes_length ..)
  exact nameAt_eq (bs := Write.stage a wr.opening) (by decide)
    (by rw [Write.stage,ok.1]; split <;> decide) ok.2.1 (b.sibling useName)

/-- Presence in an actual raw register trace, not in the writer's
postulated schedule. Recover both physical input and reply. -/
theorem located {change : Mutation} (h : change ∈ rs.filterMap Row.change) :
    ∃ before row after s, rs = before ++ row :: after ∧ row.syscall = some s ∧
      s.change = some change ∧ Observed w row.event s := by
  obtain ⟨row,hit,found⟩ := List.mem_filterMap.mp h
  obtain ⟨_,_,pos⟩ := List.mem_iff_append.mp hit
  obtain ⟨_,_,_,_,_,_,_,_,raw,step,ob,_⟩ := pub.mutation_at pos found
  exact ⟨_,_,_,_,pos,raw,step,ob⟩

theorem written {fd size rc : Nat} (h : Mutation.write fd size rc ∈ rs.filterMap Row.change) :
    fd = wr.opening.create.rc ∧ size = bs.length ∧ rc = wr.data.write.rc := by
  rw [pub.changes] at h
  simp [script] at h
  exact h.2

theorem entry_at (pos : rs.map Row.event = pre ++ e :: tail) (cmd : e.command = 4) :
    ∃ before row after s, rs = before ++ row :: after ∧ before.map Row.event = pre ∧
      row.event = e ∧ after.map Row.event = tail ∧ row.syscall = some s ∧ Observed w e s := by
  obtain ⟨_,_,_,eq,left,rfl,right⟩ := Row.split pos
  obtain ⟨_,raw,live⟩ := pub.syscall (List.mem_iff_append.mpr ⟨_,_,eq⟩) cmd
  exact ⟨_,_,_,_,eq,left,rfl,right,raw,live⟩

end Publication

end FormLang.Stage2.HostedFile.Journal
