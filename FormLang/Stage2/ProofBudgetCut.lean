import FormLang.Stage2.ProofBudgetEarlier
import FormLang.Stage2.ProofBudgetRank
import FormLang.Stage2.ProofBudgetArithmetic

/-!
# The first proof audit gap in the physical slot-21 caller

The logical trace is only used to find a verified prefix. No provisional
reply for the failing guest, not even a zero status, is delivered to the
machine. Keep the measured rank and the particular CALL, guest entry and
staged memory. A concrete stuck fetch or tick and a monitored arithmetic
failure each rule out every limit on this *packet*. Reaching the limit
alone does not establish either future return or divergence.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open HostPort (Window Deep Request push Stack Mapped)
open HostPort.Invoke (Start invocation same_env)
open HostedProof (Event Guest GuestCommand)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (audit ports Return Problem reachedSlots)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}
open ProofDriver.Budget (clear invoke invoke_count)
open HostedProof (St Clean Dispatch)
open LinuxSeed (address imageBase)
variable {pc dst : Nat} {x y : State} {regs0 : Registers} {a : St}
  {h dirty : RAM} {es pre rest : List Event} {p : ProofSource.Plan} {files : Files}
  {snap : TermQuote.Snapshot}
open ProofDriver.Budget (Before reached_at problem_iff invoke_iff clear_iff slot_clear Incomplete)
variable {i more : Nat} {caller : State}

/-- No guessed reply is needed to describe a pending physical request. -/
structure FirstCall (seed : Bytes) (w : Window) (fuel : Nat) (x : State) (h : RAM)
    (pc i : Nat) (e : Event) (m : RAM) (target : Nat) (entered : State) : Prop where
  issued : ∃ pre site caller, (guestEvents pre).length = i ∧
    Earlier seed w fuel h pc x (site+31) caller pre ∧
    (∃ disp, HostPort.fetchCall seed (site+31) = some disp ∧
      HostPort.call w.env (site+31) caller disp = some (0x180,push w site caller)) ∧
    (∀ reply, Request seed w {e with after := reply} site (push w site caller)) ∧
    ∃ d : Deep w 248, Start seed d (push w site caller) target entered
  guest : GuestCommand e
  staged : Guest e.before m
  slot : (reachedSlots seed fuel h)[i]? = some (e.command,m)
  prior : Before seed fuel i (reachedSlots seed fuel h)
  problem : Problem seed fuel e.command m
  failed : Incomplete seed fuel h

variable (c : FirstCall seed w fuel x h pc i e m target entered)

theorem first_call (ok : LinuxSeed.verify seed = true) (src : From true files p)
    (a : Prepared p snap dirty h) (bad : Incomplete seed fuel h) (stack : Stack w)
    (deep : Deep w 131072) (entry : HostPort.Entry w x) (ram : Mapped w x.mem h)
    (addr : address seed 21 = some (imageBase+pc)) :
    ∃ i e m target entered, FirstCall seed w fuel x h pc i e m target entered := by
  obtain ⟨_,_,v⟩ := visit a (ports seed fuel) (regs w x)
  obtain ⟨pre,e,tail,m,pos,guest,staged,slot,problem,early,prior⟩ := v.first_gap ok bad
  obtain ⟨start,site,caller,at21,path,call,req⟩ :=
    v.issue_prefix ok src a.input stack deep entry ram pos early
  have eq := Nat.add_left_cancel (Option.some.inj (at21.symm.trans addr))
  subst start
  have d : Deep w 248 := deep.shorten (by decide)
  obtain ⟨target,entered,guestStart⟩ := req.guest_start ok d guest
  have before := v.earlier ok ⟨e :: tail,pos.symm⟩ prior path
  refine ⟨_,e,m,target,entered,⟨pre,site,caller,rfl,before,call,?_,d,guestStart⟩,
    guest,staged,slot,prior,problem,bad⟩
  exact fun _ => {req with}

namespace FirstCall
include c

theorem remeasure (input : ProofDriver.Input h p.emit) (ok : LinuxSeed.verify seed = true)
    (tests : audit seed more h = true) :
    fuel < more ∧ (reachedSlots seed more h)[i]? = some (e.command,m) ∧
      ∃ b, invoke seed more e.command m = some b ∧ Clean seed e.command b ∧ fuel < b.count := by
  have lt : fuel < more := by
    apply Nat.lt_of_not_ge
    intro le
    have no := (ProofDriver.Budget.incomplete_iff ok).mp c.failed
    exact Bool.false_ne_true (no.symm.trans (ProofDriver.Budget.stable ok input tests le).1)
  have hit := (reached_at ok input (Nat.le_of_lt lt) c.prior).trans c.slot
  obtain ⟨b,ran,pass⟩ := clear_iff.mp (slot_clear tests (List.mem_of_getElem? hit))
  refine ⟨lt,hit,b,ran,pass,Nat.lt_of_not_ge ?_⟩
  intro le
  have ret := (invoke_iff ok).mp ran
  have short := (invoke_iff ok).mpr (show Return seed fuel e.command m b from {ret with count := le})
  exact Bool.false_ne_true (((problem_iff ok).mp c.problem).symm.trans (clear_iff.mpr ⟨_,short,pass⟩))

theorem permanent (input : ProofDriver.Input h p.emit) (ok : LinuxSeed.verify seed = true)
    (bad : ∀ k, Problem seed k e.command m) (limit : Nat) : audit seed limit h = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨_,_,_,ran,good,_⟩ := c.remeasure input ok pass
  exact Bool.false_ne_true (((problem_iff ok).mp (bad limit)).symm.trans (clear_iff.mpr ⟨_,ran,good⟩))

/-- At the real guest entry, with the same translation as the proof
caller. These are ordinary execution alternatives, not a trap model. -/
theorem diagnosis (input : ProofDriver.Input h p.emit) :
    (∃ z pc, Steps seed w.env target entered pc z fuel ∧ pc ≠ returnIP ∧
      ¬ ∃ n y, n ≤ fuel ∧ Steps seed w.env target entered returnIP y n) ∨
    (∃ k pc z, k < fuel ∧ Steps seed w.env target entered pc z k ∧ pc ≠ returnIP ∧
      (fetch seed pc = none ∨ ∃ op, fetch seed pc = some op ∧ tick w.env pc z op = none) ∧
      (¬ ∃ n y, Steps seed w.env target entered returnIP y n) ∧ ∀ l, audit seed l h = false) ∨
    (∃ d : Deep w 248, ∃ n z, n ≤ fuel ∧ Steps seed w.env target entered returnIP z n ∧
      HostedProof.clear seed e.command (invocation d target entered n z) = false ∧
      CarryAt seed w target entered n z ∧
      ((e.command = 10 ∧ TermParserGuest.UnexpectedCarry seed d.window entered target n z) ∨
        e.command = 11 ∨ e.command = 12 ∨ e.command = 14) ∧ ∀ l, audit seed l h = false) := by
  obtain ⟨_,_,_,_,_,_,request,d,start⟩ := c.issued
  have req : Request seed w e _ _ := request e.after
  rcases guest_gap req start c.guest c.staged c.problem with miss | ⟨n,z,le,path,bad⟩
  · rcases guest_prefix miss with ⟨pc,z,path,ne⟩ | ⟨k,pc,z,lt,path,ne,stuck,no⟩
    · exact .inl ⟨z,pc,path,ne,miss⟩
    refine .inr (.inl ⟨k,pc,z,lt,path,ne,stuck,no,c.permanent input start.verified ?_⟩)
    intro l
    apply (guest_problem_iff req start c.staged).mpr
    exact .inl fun ⟨n,y,_,run⟩ => no ⟨n,y,run⟩
  obtain ⟨carry,kind⟩ := guest_arithmetic req start path bad
  exact .inr (.inr ⟨d,n,z,le,path,bad,carry,kind,c.permanent input start.verified
    (permanently_unclear req start c.staged path bad)⟩)

end FirstCall

end FormLang.Stage2.ProofGate.Port
