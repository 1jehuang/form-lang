import FormLang.Stage2.ProofBudgetPhysical
import FormLang.Stage2.ProofBudgetStability

/-!
# A failed budget at a physical proof guest entry

The request and the fetched launch fix the physical guest input, not the
reply. Relocation preserves the instruction count, mapped output and exact
arithmetic monitor (including the special parser at command 10). A missing
bounded return does not imply that a proof was rejected or that a larger
budget will suffice.

The ordinary LinuxExec model still requires the verified immutable image,
stable translation, private stack and uninterrupted ordinary RAM execution.
A missing fetch or tick means no ordinary transition in this model, not a
diagnosis of the underlying machine or kernel. Counts start at guest entry.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open LinuxExec.Staging (window)
open HostPort (Window Deep Request)
open HostPort.Invoke (Start invocation answer answer_request same_env)
open HostedProof (Event Guest GuestCommand Nested clear)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (Return Problem)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}

/-- Physical staging proves that the sparse evaluator's word truncation
is invisible, even without a complete returning trace. -/
private theorem sparse_input (req : Request seed w e site u)
    (start : Start seed d u target entered) (staged : Guest e.before m) :
    Guest e.before (LinuxExec.view window (ProofDriver.Budget.start m)).mem := by
  intro i hi
  rw [ProofDriver.Budget.word _ hi,← staged i hi,start.input req i hi]
  exact (Nat.mod_eq_of_lt (d.window.word_lt (.ram hi) entered.mem)).symm

/-- Replay a sparse return. The event supplied to `Start.replay` gets its
reply from this very return, never from an assumption about `e.after`. -/
theorem guest_of_return (req : Request seed w e site u) (start : Start seed d u target entered)
    (staged : Guest e.before m) (ret : Return seed fuel e.command m r) :
    ∃ b, Steps seed w.env target entered returnIP b r.count ∧
      Same (LinuxExec.view d.window b).mem (LinuxExec.view r.window r.final).mem ∧
      clear seed e.command (invocation d target entered r.count b) = clear seed e.command r := by
  have pc : target = r.start := Nat.add_left_cancel (Option.some.inj ((start.slot req).symm.trans ret.slot))
  subst target
  have call : Nested seed (answer e r) r := by
    refine ⟨?_,?_,ret.slot,ret.steps,HostedProof.guest_overlay _ _⟩
    · rw [ret.bank,ret.input]; exact ProofDriver.Budget.entry _
    · rw [ret.bank,ret.input]; exact sparse_input (e := e) req start staged
  have blank : HostPort.Invoke.Fresh r := by
    unfold HostPort.Invoke.Fresh
    rw [ret.bank,ret.input]
    exact ProofDriver.Budget.fresh _
  obtain ⟨b,back,out,check⟩ := start.replay (answer_request req r) call blank
  exact ⟨b,back,fun i hi => (out i hi).symm.trans (call.output i hi),Bool.eq_iff_iff.mpr check.symm⟩

/-- A return on the caller's own translation supplies a sparse return with
exactly the same count, output and monitor, including a failed monitor. -/
theorem guest_to_return (req : Request seed w e site u) (start : Start seed d u target entered)
    (staged : Guest e.before m) (bound : n ≤ fuel) (path : Steps seed w.env target entered returnIP z n) :
    ∃ r, Return seed fuel e.command m r ∧ r.count = n ∧
      Same (LinuxExec.view d.window z).mem (LinuxExec.view r.window r.final).mem ∧
      clear seed e.command (invocation d target entered n z) = clear seed e.command r := by
  obtain ⟨_,g⟩ := start.guest
  have regs (i) (hi : i ≤ 26) :
      (LinuxExec.view window (ProofDriver.Budget.start m)).regs i = (LinuxExec.view d.window entered).regs i :=
    (ProofDriver.Budget.fresh m i hi).trans (start.fresh i hi).symm
  have ram : Same (LinuxExec.view window (ProofDriver.Budget.start m)).mem
      (LinuxExec.view d.window entered).mem :=
    fun i hi => (sparse_input req start staged i hi).symm.trans (start.input req i hi)
  have run := path
  rw [← same_env d] at run
  obtain ⟨b,steps,_⟩ := HostPort.Replay.relocate start.verified g start.toEntry
    (ProofDriver.Budget.entry m) regs ram run
  let old : Invocation := ⟨window,ProofDriver.Budget.start m,target,n,b⟩
  have ret : Return seed fuel e.command m old := ⟨rfl,rfl,start.slot req,bound,steps⟩
  obtain ⟨a,back,out,check⟩ := guest_of_return req start staged ret
  have eq : a = z := (back.unique path).2
  subst a
  exact ⟨old,ret,rfl,out,check⟩

/-- The physical and sparse failure predicates agree even without an
audit, a return assumption or a hypothesis on any guest status word. -/
theorem guest_problem_iff (req : Request seed w e site u) (start : Start seed d u target entered)
    (staged : Guest e.before m) :
    Problem seed fuel e.command m ↔
      (¬ ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n) ∨
      ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n ∧
        clear seed e.command (invocation d target entered n z) = false := by
  constructor
  · rintro (miss | ⟨r,ret,bad⟩)
    · left
      rintro ⟨n,z,le,path⟩
      obtain ⟨r,ret,_⟩ := guest_to_return req start staged le path
      exact miss ⟨r,ret⟩
    obtain ⟨b,back,_,eq⟩ := guest_of_return req start staged ret
    exact .inr ⟨r.count,b,ret.count,back,eq.trans bad⟩
  rintro (miss | ⟨n,z,le,path,bad⟩)
  · left
    rintro ⟨r,ret⟩
    obtain ⟨b,back,_⟩ := guest_of_return req start staged ret
    exact miss ⟨r.count,b,ret.count,back⟩
  obtain ⟨r,ret,_,_,eq⟩ := guest_to_return req start staged le path
  exact .inr ⟨r,ret,eq.symm.trans bad⟩

/-- Specialize the entry correspondence to the six proof commands. -/
theorem guest_gap (req : Request seed w e site u) (start : Start seed d u target entered)
    (_guest : GuestCommand e) (staged : Guest e.before m) (bad : Problem seed fuel e.command m) :
    (¬ ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n) ∨
    ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n ∧
      clear seed e.command (invocation d target entered n z) = false :=
  (guest_problem_iff req start staged).mp bad

/-- A failed ordinary transition bounds *all* paths from this entry.
In particular the stuck alternative cannot also consume the full fuel. -/
private theorem stuck_bound {pc stop k : Nat} {y : State}
    (path : Steps seed w.env target entered pc z k)
    (stuck : fetch seed pc = none ∨ ∃ op, fetch seed pc = some op ∧ tick w.env pc z op = none)
    (other : Steps seed w.env target entered stop y n) : n ≤ k := by
  induction path generalizing n with
  | refl =>
    cases other with
    | refl => exact Nat.le_refl _
    | step get move _ =>
      rcases stuck with miss | ⟨op,hit,dead⟩
      · rw [get] at miss; contradiction
      cases Option.some.inj (hit.symm.trans get)
      rw [dead] at move; contradiction
  | step f t _ ih =>
    cases other with
    | refl => exact Nat.zero_le _
    | step get move rest =>
      cases Option.some.inj (f.symm.trans get)
      cases Option.some.inj (t.symm.trans move)
      exact Nat.succ_le_succ (ih stuck rest)

/-- Extend a missed budget one ordinary instruction at a time. The first
alternative leaves open a later return. In the second a specific failed
fetch or tick rules out a return at *any* instruction count. -/
theorem guest_prefix (miss : ¬ ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n) :
    (∃ pc z, Steps seed w.env target entered pc z fuel ∧ pc ≠ returnIP) ∨
    ∃ k pc z, k < fuel ∧ Steps seed w.env target entered pc z k ∧ pc ≠ returnIP ∧
      (fetch seed pc = none ∨ ∃ op, fetch seed pc = some op ∧ tick w.env pc z op = none) ∧
      ¬ ∃ n y, Steps seed w.env target entered returnIP y n := by
  induction fuel with
  | zero =>
    refine .inl ⟨target,entered,.refl,?_⟩
    rintro rfl
    exact miss ⟨0,entered,Nat.zero_le _,.refl⟩
  | succ fuel ih =>
    have prev : ¬ ∃ n y, n ≤ fuel ∧ Steps seed w.env target entered returnIP y n := by
      rintro ⟨n,y,le,run⟩
      exact miss ⟨n,y,Nat.le.step le,run⟩
    rcases ih prev with ⟨pc,z,path,ne⟩ | ⟨k,pc,z,lt,rest⟩
    · have next : (fetch seed pc = none ∨ ∃ op, fetch seed pc = some op ∧ tick w.env pc z op = none) ∨
          ∃ j y, Steps seed w.env pc z j y 1 := by
        cases get : fetch seed pc with
        | none => exact .inl (.inl rfl)
        | some op =>
          cases move : tick w.env pc z op with
          | none => exact .inl (.inr ⟨op,rfl,move⟩)
          | some p => exact .inr ⟨p.1,p.2,.step get move .refl⟩
      rcases next with stuck | ⟨j,y,step⟩
      · refine .inr ⟨fuel,pc,z,Nat.lt_succ_self _,path,ne,stuck,?_⟩
        rintro ⟨n,b,run⟩
        exact prev ⟨n,b,stuck_bound path stuck run,run⟩
      refine .inl ⟨j,y,path.trans step,?_⟩
      rintro rfl
      exact miss ⟨fuel+1,y,Nat.le_refl _,path.trans step⟩
    exact .inr ⟨k,pc,z,Nat.lt_succ_of_lt lt,rest⟩

end FormLang.Stage2.ProofGate.Port
