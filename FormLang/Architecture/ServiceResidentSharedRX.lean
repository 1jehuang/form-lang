import FormLang.Architecture.ServiceResidentSharedDefs
import FormLang.Architecture.ServiceResidentFrontDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 ServiceResidentPacked ServiceResidentBus
open ServicePilotWirePoll (Status)

private theorem moveRX {s : S} {pc op k} {st d : Status} {m : BootByteWalk.Bytes}
    (atPC : s.pc = pc) (range : 0x11e203 ≤ pc ∧ pc ≤ 0x11e263)
    (code : fetch s.base.m.mem pc = some (op,k))
    (eq : act st d op k (input m s) = input m (act st d op k s)) :
    step st d (input m s) = (step st d s).map (input m) := by
  have frame : fetch (input m s).base.m.mem pc = fetch s.base.m.mem pc := by
    unfold fetch ServiceLoader.block
    apply congrArg decode
    apply congrArg List.ofFn
    funext i
    simp only [Prime.image, input, backing]
    rw [fill_safe]
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  have ports : port (input m s) op = port s op := by cases op <;> rfl
  unfold step
  rw [show (input m s).pc = pc from atPC, atPC, frame, code]
  split
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, ports, eq]
  split <;> rfl

private theorem inRX (s : S) (st d : Status) (m : BootByteWalk.Bytes) :
    act st d .input 1 (input m s) = input m (act st d .input 1 s) := by
  simp only [act, input]
  split <;> rename_i h <;> simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem rx {x d s} (a : Tracked x d s) (t : Text x.m.mem) (st : Status) (m : BootByteWalk.Bytes) :
    step st d (input m s) = (step st d s).map (input m) := by
  have live := a.text t
  cases a.site with
  | address h _ => exact moveRX h (by decide) (at_11e21d live) rfl
  | poll p =>
    cases p with
    | limit h => exact moveRX h (by decide) (at_11e222 live) rfl
    | jump h => exact moveRX h (by decide) (at_11e227 live) rfl
    | ready h => exact moveRX h (by decide) (at_11e230 live) rfl
    | hit h => exact moveRX h (by decide) (at_11e232 live) rfl
    | dec h => exact moveRX h (by decide) (at_11e234 live) rfl
    | empty h => exact moveRX h (by decide) (at_11e237 live) rfl
    | port h => exact moveRX h (by decide) (at_11e239 live) rfl
    | input h => exact moveRX h (by decide) (at_11e23e live) (inRX s st d m)
    | test h => exact moveRX h (by decide) (at_11e23f live) rfl
    | clean h => exact moveRX h (by decide) (at_11e241 live) rfl
    | error h => exact moveRX h (by decide) (at_11e243 live) rfl
  | data p =>
    cases p with
    | bump h => exact moveRX h (by decide) (at_11e245 live) rfl
    | port h => exact moveRX h (by decide) (at_11e249 live) rfl
    | input h => exact moveRX h (by decide) (at_11e24e live) (inRX s st d m)
    | store h pos di _ =>
      refine moveRX h (by decide) (at_11e24f live) ?_
      have bound := a.bound
      have slot : cell ((s.di+2^64-1)%2^64) = 0x11b408 := by unfold cell; omega
      have safe : Safe 0x11b408 := by decide
      simp only [act, input, backing, store, XSt.setM, slot, fill_safe _ _ _ safe, fill_upd _ _ safe]
  | last p =>
    cases p with
    | compare h => exact moveRX h (by decide) (at_11e252 live) rfl
    | again h => exact moveRX h (by decide) (at_11e259 live) rfl
    | reject h => exact moveRX h (by decide) (at_11e263 live) rfl
    | zero h => exact moveRX h (by decide) (at_11e203 live) rfl
    | inspect h _ =>
      refine moveRX h (by decide) (at_11e25b live) ?_
      have safe : Safe (s.pc+8-0x2e5b) := by rw [h]; decide
      simp only [act, input, backing, fill_safe _ _ _ safe]
    | ret h _ =>
      refine moveRX h (by decide) (at_11e205 live) ?_
      have safe : Safe s.sp := by rw [a.stack (by omega)]; decide
      simp only [act, input, backing, fill_safe _ _ _ safe]
    | failed h _ _ | done h _ =>
      have halt : stopped s.pc := by rw [h]; decide
      simp only [step, input, halt, ↓reduceIte, Option.map_none]

#print axioms rx
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
