import FormLang.Stage2.HostPortLanding

/-!
# Fetched x86 traces with chronological returning services

All ordinary stretches are the original `LinuxExec.Steps`. Its scalar
instruction set has no E8, so add only the near relative CALL (Intel SDM
253665-086US, Vol. 2, 64-bit, CET disabled). The pushed RIP is the next
byte address, not a fixed dispatcher return constant. Every service is
bracketed by this decoded CALL and the launcher's decoded RET. The four
continuation NOPs are also fetched. As with `LinuxExec`, the RX image is
immutable and separate from translated ordinary data memory.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State)

/-- CALL rel32: decrement the stack, store the absolute return address,
then add the signed displacement to the file offset of the fall-through. -/
def call (env : Env) (pc : Nat) (x : State) (d : Int) : Option (Nat × State) := do
  let sp := x.reg .rsp - 8
  let v := UInt64.ofNat (imageBase + (pc+5))
  let m ← (MemoryAccess.store env x.mem sp.toNat 8 v.toNat).toOption
  LinuxExec.jump (pc+5) d {x.set .rsp sp with mem := m}

/-- The only non-instruction transition is `allowed` together with `effect`,
from dispatch to its permitted service exit. No service gets to choose the
CALL displacement, the stack pop, the continuation or any caller row. -/
structure Action (bs : Bytes) (w : Window) (service : Service) (history : List Event) (ev : Event)
    (ip : Nat) (caller x : State) (exit : Nat) (y post : State) : Prop where
  called : ∃ d, fetchCall bs (ip+31) = some d ∧ call w.env (ip+31) caller d = some (0x180,x)
  request : Request bs w ev ip x
  command : Command ev
  allowed : service history ev
  landing : Landing bs ev exit
  effect : Effect w x ev y
  pop : LinuxExec.Steps bs w.env exit y (ip+36) post 1
  pad : LinuxExec.Steps bs w.env (ip+36) post (ip+40) post 4

/-- Count events, not wall time. Counts on each ordinary stretch count
individual x86 instructions. No count is assigned to an abstract body. -/
inductive Steps (bs : Bytes) (w : Window) (service : Service) :
    List Event → Nat → State → Nat → State → List Event → Prop where
  | silent {history pc x dst z n} : LinuxExec.Steps bs w.env pc x dst z n →
      Steps bs w service history pc x dst z []
  | cons {history pc x dst z ip caller u exit v post ev es n} :
      LinuxExec.Steps bs w.env pc x (ip+31) caller n →
      Action bs w service history ev ip caller u exit v post →
      Steps bs w service (history ++ [ev]) (ip+40) post dst z es →
      Steps bs w service history pc x dst z (ev :: es)

namespace Steps
variable {bs : Bytes} {w : Window} {service : Service} {history pre es fs : List Event}
  {ev : Event} {pc j dst n : Nat} {x y z : State}

theorem prepend (first : LinuxExec.Steps bs w.env pc x j y n)
    (last : Steps bs w service history j y dst z es) : Steps bs w service history pc x dst z es := by
  cases last with
  | silent run => exact .silent (first.trans run)
  | cons run act tail => exact .cons (first.trans run) act tail

theorem trans (first : Steps bs w service history pc x j y es)
    (last : Steps bs w service (history ++ es) j y dst z fs) :
    Steps bs w service history pc x dst z (es ++ fs) := by
  induction first with
  | silent run => exact prepend run (by simpa using last)
  | cons run act _ ih => exact .cons run act (ih (by simpa using last))

/-- Recover the physical state at *this occurrence*, including the stack
word, input registers and byte-level response. Equal events at different
positions need not execute in the same machine or external state. -/
theorem at_event (run : Steps bs w service history pc x dst z (pre ++ ev :: es)) :
    ∃ ip caller u exit v post,
      Steps bs w service history pc x (ip+31) caller pre ∧
      Action bs w service (history ++ pre) ev ip caller u exit v post ∧
      Steps bs w service ((history ++ pre) ++ [ev]) (ip+40) post dst z es := by
  induction pre generalizing history pc x with
  | nil =>
    cases run with
    | cons first act tail => simp only [List.append_nil]; exact ⟨_,_,_,_,_,_,.silent first,act,tail⟩
  | cons e pre ih =>
    cases run with
    | cons first act tail =>
      obtain ⟨_,_,_,_,_,_,before,event,after⟩ := ih tail
      simp only [List.append_assoc,List.singleton_append] at event after ⊢
      exact ⟨_,_,_,_,_,_,.cons first act before,event,after⟩

theorem dialogue (run : Steps bs w service history pc x dst z es) : Dialogue service history es := by
  induction run with
  | silent => exact .nil
  | cons _ act _ ih => exact .cons act.allowed ih

end Steps
end FormLang.Stage2.HostPort
