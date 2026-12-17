import FormLang.Stage2.HostPortLogReturn
import FormLang.Stage2.LinuxFileCalls

/-!
# Exact bytes accounted for by a diagnostic write

The Linux write interpretation is explicit: a returned count describes
that many bytes from the passed user buffer, in order. We check all those
reads from the syscall state. Neither reaching a syscall nor the machine's
count comparison proves anything about Linux, the ultimate sink of fd 1,
or persistence. An errno is not a report of a zero-byte transfer.
-/
namespace FormLang.Stage2.HostPort.Log
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify)
open ProofJobs (Cells)

/-- A count-bearing stdout transfer, stated solely at the syscall boundary.
It knows neither the command page nor the text the host wanted to print. -/
structure Delivered (w : Window) (u reply : State) (out : Cells) : Prop where
  write : (Raw.args u).number = 1
  stdout : (Raw.args u).arg1 = 1
  count : (reply.reg .rax).toNat = out.length
  limit : out.length ≤ (Raw.args u).arg3
  reads : Print.Data w.env u.mem (Raw.args u).arg2 out

variable {bs : Bytes} {w : Window} {ev : Event} {x u reply : State} {ip : Nat} {data out : Cells}

/-- All and only the bytes reported by a valid count. A short result does
not require a second read from any address past the reported prefix. -/
theorem Ready.delivered_iff (h : Ready bs w ev ip x data u) :
    Delivered w u reply out ↔ (reply.reg .rax).toNat ≤ data.length ∧
      out = data.take (reply.reg .rax).toNat := by
  constructor
  · intro seen
    have le := Nat.le_trans seen.limit (Nat.le_of_eq h.count)
    rw [seen.count]
    refine ⟨le,List.ext_getElem (List.length_take_of_le le).symm ?_⟩
    intro i hi _
    rw [List.getElem_take]
    exact Except.ok.inj ((seen.reads i hi).symm.trans (h.bytes i (Nat.lt_of_lt_of_le hi le)))
  · rintro ⟨le,rfl⟩
    have len := List.length_take_of_le le
    refine ⟨?_,?_,len.symm,?_,?_⟩
    · rw [h.args]; rfl
    · rw [h.args]; rfl
    · rw [len,h.count]; exact le
    · intro i hi
      rw [List.getElem_take]
      exact h.bytes i _

theorem Ready.full_iff (h : Ready bs w ev ip x data u) :
    Delivered w u reply data ↔ (reply.reg .rax).toNat = data.length := by
  refine ⟨fun d => d.count,fun full => h.delivered_iff.mpr ?_⟩
  rw [full,List.take_length]; exact ⟨Nat.le_refl _,rfl⟩

/-- No write retry. Even with well-defined delivered bytes the control
transfer on a short write is to the exit syscall, not RET. -/
theorem Ready.short (h : Ready bs w ev ip x data u) (ok : verify bs = true)
    (short : (reply.reg .rax).toNat < data.length) :
    Refused bs w ev ip x data u reply ∧ Delivered w u reply (data.take (reply.reg .rax).toNat) :=
  ⟨(h.refused_iff ok).mpr (Nat.ne_of_lt short),h.delivered_iff.mpr ⟨Nat.le_of_lt short,rfl⟩⟩

/-- Unlike an empty *request*, a zero count from the OS on this path fails. -/
theorem Ready.zero (h : Ready bs w ev ip x data u) (ok : verify bs = true)
    (zero : (reply.reg .rax).toNat = 0) :
    Refused bs w ev ip x data u reply ∧ Delivered w u reply [] := by
  have stop := h.short (reply := reply) ok (by rw [zero]; exact h.bounds.positive)
  rwa [zero,List.take_zero] at stop

/-- Every Linux -1 through -4095 encoding fails before releasing the buffer.
No output count can be certified from an error indication. -/
theorem Ready.errno (h : Ready bs w ev ip x data u) (ok : verify bs = true) (e : Fin 4095)
    (rc : (reply.reg .rax).toNat = LinuxFile.returned (some e) 0) :
    Refused bs w ev ip x data u reply ∧ ¬∃ out, Delivered w u reply out := by
  have over : data.length < (reply.reg .rax).toNat := by
    rw [rc,LinuxFile.returned]; have := h.bounds.cap; omega
  refine ⟨(h.refused_iff ok).mpr (Nat.ne_of_gt over),?_⟩
  rintro ⟨out,seen⟩
  exact Nat.not_le_of_gt over (h.delivered_iff.mp seen).1

end FormLang.Stage2.HostPort.Log
