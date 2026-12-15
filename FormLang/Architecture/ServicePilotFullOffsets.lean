import FormLang.Architecture.ServicePilotCutRx

/-! Zero-based attempted byte indices for the maximum window in `serial_faults.c`.
The five greeting bytes precede six strides of 270 input, three reply and one echo byte. -/
namespace FormLang.Architecture.ServicePilotFullOffsets
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet Window transfers)
open ServicePilotWireWindow (traffic framed volume_eq)
open ServicePilotWirePoll (ByteOp ops bytes hello)
open ServicePilotWireStop (Cut Reason)
open ServicePilotMailExamples (serial maximum)

private theorem full (p : Packet) (h : p ∈ maximum) : (framed p).length = 270 := by
  have sizes : maximum.map (fun q => (framed q).length) = List.replicate 6 270 := by decide +kernel
  have mem := List.mem_map_of_mem (f := fun q => (framed q).length) h
  rw [sizes] at mem
  exact (List.mem_replicate.mp mem).2

private theorem strides (ps : List Packet) (sub : ps ⊆ maximum) :
    transfers ps = 274 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have size := full p (sub (by simp))
    rw [transfers, ih (fun _ h => sub (List.mem_cons_of_mem _ h)), List.length_cons]
    unfold framed at size
    omega

variable {rs : List (Nat × Response)} {u : Words}

theorem length (win : Window serial maximum rs u) :
    (ops (hello :: traffic 6 maximum rs)).length = 1649 := by
  change (bytes hello ++ ops (traffic 6 maximum rs)).length = _
  rw [List.length_append, ServicePilotWirePoll.length, volume_eq win, strides _ (List.Subset.refl _)]
  rfl

private theorem positions (xs : List ByteOp) (i : Nat) :
    (∃ moved bad rest, moved ++ bad :: rest = xs ∧ moved.length = i) ↔ i < xs.length := by
  constructor
  · rintro ⟨ys,b,zs,rfl,rfl⟩
    simp
  · intro h
    refine ⟨xs.take i,xs[i],xs.drop (i+1),?_,?_⟩
    · rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]

theorem indices (win : Window serial maximum rs u) (i : Nat) :
    (∃ moved bad rest, moved ++ bad :: rest = ops (hello :: traffic 6 maximum rs) ∧
      moved.length = i) ↔ i < 1649 := by
  rw [positions, length win]

/-- Debit starts at the first reply attempt. Release waits for the echo to succeed. -/
theorem offsets {moved : List ByteOp} {bad : ByteOp} {c : Cut}
    (loc : ServicePilotCutRx.Location serial maximum moved bad c) :
    moved.length < 1649 ∧ c.paid.length = (moved.length - 5 + 4) / 274 ∧
      c.released.length = (moved.length - 5) / 274 := by
  have helloLen : (bytes hello).length = 5 := rfl
  rcases loc with ⟨i,rfl,lt,_,rfl⟩ | ⟨qs,p,bs,us,t,r,v,here,eq,win,_,rfl,part⟩
  · simp only [List.length_take,helloLen,Cut.paid,Reason.extra,List.length_append,List.length_nil]
    omega
  have sub : qs ⊆ maximum := by rw [eq]; exact List.subset_append_left _ _
  have size := full p (by rw [eq]; simp)
  have six : maximum.length = 6 := rfl
  rw [eq,List.length_append,List.length_cons] at six
  simp only [List.length_append,helloLen,ServicePilotWirePoll.length,volume_eq win,strides qs sub]
  rcases part with ⟨i,lt,rfl,_,rfl⟩ | ⟨i,le,rfl,_,rfl⟩
  · simp only [bytes,List.length_take,List.length_map,Cut.paid,Reason.extra,List.length_append,
      List.length_nil]
    omega
  · simp only [bytes,List.length_take,List.length_map,Cut.paid,Reason.extra,List.length_append,
      List.length_cons,List.length_nil]
    omega

end FormLang.Architecture.ServicePilotFullOffsets
