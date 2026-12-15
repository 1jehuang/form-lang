import FormLang.Architecture.ServiceResidentAt
import FormLang.Architecture.ServiceResidentExpired
import FormLang.Architecture.ServiceResidentPrivate

/-!
# Interrupt safety of each paid occurrence

Recover the actual caller and its debit at an arbitrary publication cut.
The normal path may already include two timer returns. The alternative
third delivery branches from this SAME staged state, not from the final
bank of a successful capture. No later publication is assumed on failure.
As in the boot probes, IRQ0 must be raised and unshadowed at a modeled
Invoke boundary. The credit is an event count, not an elapsed time.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Sys.X86Trap (St)
open Sys.KService (Request Bank)
open ServiceResidentCalls (work)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPoint (Point)
open ServicePilotTickReplay (Segment)
open ServicePilotInvokeSafety (entryState)
open ServicePilotLiveDecode (bytes)
open ServicePilotRetirement (snapshot Endpoint Completed)
open ServicePilotPrefixTimer (Prefix entry)
open ServicePilotNormal (guest)
open Preemption (Device Invocation Template)

variable {ram : BootByteWalk.Bytes} {c z out next o x y : XSt} {q : Request} {d : Device}
  {a : St} {n k pc credit nonce : Nat} {e : Entry} {t : Bank}

/-- The pending instruction, not just the last completed instruction. -/
structure Boundary (ram : BootByteWalk.Bytes) (c : XSt) (d : Device) (a : St)
    (y : XSt) (pc credit k n : Nat) : Prop where
  cost : k ≤ n
  user : UserSafety.Safe ram y pc
  gate : ∀ irr : Nat → Bool, irr 0 = true →
    let state := snapshot resident (bytes c) a y pc
    let result := ServicePilotHandler.handle resident (entry y state d.gf)
    TimerGate.Delivered y state d.gf irr ∧
    (credit = 3 → result = some ⟨.dispatch,true,2⟩) ∧
    (credit = 2 → result = some ⟨.dispatch,true,1⟩) ∧
    (credit = 1 → result = some ⟨.retire,true,0⟩)

private theorem boundary {mem : BootByteWalk.Bytes} (cost : k ≤ n)
    (safe : UserSafety.Safe ram y pc) (p : Prefix mem a y pc k credit) :
    Boundary ram c d a y pc credit k n := by
  refine ⟨cost,safe,fun irr raised => ?_⟩
  rw [← TimerGate.snapshot_eq mem]
  exact ⟨TimerGate.deliver_prefix p d.gf irr raised,TimerGate.outcomes p d.gf irr raised⟩

/-- Unpublished row: the new account is present but this sequence number
has not yet been written to the controller's response counter. -/
structure Debit (nonce : Nat) (t : Bank) (e : Entry) (c : XSt) : Prop where
  bank : Admission.Holds t c
  owner : Admission.account Admission.bankLayout c e.frame.owner = e.post
  serial : c.m.mem 0x11b400 + 1 = e.number
  boot : c.m.mem 0x11b408 = nonce

theorem Debit.frame (atCall : Debit nonce t e c) (hi : e.frame.owner < 16)
    (keep : ∀ p, 0x11b020 ≤ p → y.m.mem p = c.m.mem p) : Debit nonce t e y := by
  have held : Admission.Holds t y := atCall.bank.transport fun p lo _ => keep p (by omega)
  exact ⟨held, (held _ hi).trans ((atCall.bank _ hi).symm.trans atCall.owner),
    by rw [keep _ (by decide),atCall.serial],(keep _ (by decide)).trans atCall.boot⟩

/-- Both the reference and every possible resumed continuation are safe.
A third delivery has no successful retirement path. The debit is preserved
at the failure branch BEFORE the terminal wipe clears even the bank. -/
structure Protected (nonce : Nat) (t : Bank) (e : Entry)
    (cl : Template ram q c d a z n next o) : Prop where
  staged : Debit nonce t e c
  reference : ∀ {pc y k}, Segment (entryState d.setup c q a) pc y k →
    Boundary ram c d a y pc 3 k n
  resumed : ∀ {v credit pc y x k}, Point cl v credit pc y x k →
    Boundary ram c d v x pc credit k n
  expire : ∀ b g : Tick, ∀ irr : Nat → Bool, irr 0 = true →
    ∀ i j k : Nat, i+j+k ≤ n → ∃ stop,
      Expired.Failure cl b g irr i j k stop ∧ Debit nonce t e stop

theorem protect (cl : Template ram q c d a z n next o)
    (ref : Preemption.Reference ram q c d a z n) (hi : e.frame.owner < 16)
    (debit : Debit nonce t e c) : Protected nonce t e cl := by
  refine ⟨debit,?_,?_,?_⟩
  · intro pc y k seg
    exact boundary (UserSafety.reference_bound cl seg) (UserSafety.reference cl seg)
      (cl.every seg).timer
  · intro v credit pc y x k point
    exact boundary (UserSafety.resumed_bound point) (UserSafety.resumed point) point.timer
  · intro b g irr raised i j k le
    obtain ⟨stop,fail⟩ := Expired.abort cl ref.ready.idle b g irr raised i j k le
    refine ⟨stop,fail,debit.frame hi ?_⟩
    intro p lo
    rw [fail.before p lo]
    exact congrArg (fun w : XSt => w.m.mem p) ref.fixed

open Controller (Inputs Delivery)
open Sys.KReady.Progress (Round)
variable {f : Inputs} {s : Bank} {fs : List Sys.KServiceSession.Frame}
  {input output : Bytes} {h : Header} {bs : List Batch} {es : List Entry} {u : State} {rs : List Round}

private theorem issued (call : Delivery ram f nonce n s t fs x e y k)
    (hi : e.frame.owner < 16) (hand : ServiceResidentStage.Handoff q (Admission.issue x e.frame.owner) c) :
    Debit nonce t e c := by
  have held : Admission.Holds t c := call.post.paidBefore.transport fun p lo bound =>
    hand.frame _ (by omega) (.inl bound)
  have low : ∀ p, 0x11b020 ≤ p → p < 0x11b800 → c.m.mem p = x.m.mem p :=
    fun p lo lt => (hand.frame p lo (.inl (by omega))).trans (Admission.frame x hi p (.inl lt))
  exact ⟨held,(held _ hi).trans call.balance.symm,
    by rw [low _ (by decide) (by decide),call.before.seq,call.number],
    (low _ (by decide) (by decide)).trans call.before.boot⟩

/-- The retiring endpoint comes from the chosen interrupt plan. Other
possible cuts and the refusal branch share its exact debited input. -/
structure PaidCut (ram : BootByteWalk.Bytes) (d : Device) (nonce : Nat) (s t : Bank)
    (x : XSt) (e : Entry) (q : Request) (y : XSt) (j : Nat) : Prop where
  entitled : ServiceResidentCalls.Paid s e.frame q
  cleared : ServicePilotRecurring.Cleared y
  staging : ∀ p, 0x11b900 ≤ p → p < 0x11c100 → Scrub.Low.byte y p = 0
  path : ∃ c a z out n reset next o, ∃ cl : Template ram q c d a z n next o,
    ServiceResidentStage.Handoff q (Admission.issue x e.frame.owner) c ∧
    Preemption.Reference ram q c d a z n ∧ Protected nonce t e cl ∧
    (∃ v w, Preemption.Path cl (d.plan n) v w ∧ v.cs = 0x23 ∧ w.m.mem 0x113000 = 0 ∧
      Endpoint resident q (guest resident c a) w ∧
      Completed resident q (guest resident c a) w v (bytes c) d.gf out) ∧
    ServiceResidentReset.Complete q (Admission.issue x e.frame.owner) c out reset ∧
    y = ServicePilotRestoreRaw.raw reset c.m.mem ∧ e.response = Guest.Low.Wrapper.response reset ∧
    j = ServiceResidentStage.cost q.code.length + (n+3) + 4126

theorem paid_cut (call : Delivery ram f nonce n s t fs x e y k)
    (hi : e.frame.owner < 16) (paid : work e = some q) :
    PaidCut ram (f (e.number-1)) nonce s t x e q y k := by
  rw [call.number,Nat.add_sub_cancel]
  obtain ⟨entitled,clean,staged,c,a,z,out,m,reset,hand,inv,complete,raw,response,cost⟩ :=
    call.paid paid
  obtain ⟨next,o,cl,path⟩ := inv.run
  exact ⟨entitled,clean,staged,c,a,z,out,m,reset,next,o,cl,hand,inv.ref,
    protect cl inv.ref hi (issued call hi hand),path,complete,raw,response,cost⟩

/-- Locate a specific paid occurrence, even when owner and payload repeat.
Only successful publication uses the final bank and sequence update. -/
theorem Execution.at_paid (run : Execution ram x f input output h bs es u rs y k)
    (he : e ∈ es) (paid : work e = some q) :
    ∃ v, Publication ram f h.nonce (Controller.start x h) es (Traffic.schedule h bs) k e v ∧
    ∃ src s t fs, Delivery ram f h.nonce (e.number-1) s t fs src e v (billed e) ∧
      billed e ≤ k ∧ Controller.CleanStage src ∧
      Controller.Sanitized ram e fs (Controller.publish v e.frame.owner) ∧
      PaidCut ram (f (e.number-1)) h.nonce s t src e q v (billed e) := by
  obtain ⟨v,pub,_⟩ := run.at_entry he
  obtain ⟨n,s,t,fs,src,_,_,_,_,call,stage,clean,_,_,limit⟩ := pub.sanitized
  have num : e.number-1 = n := by rw [call.number,Nat.add_sub_cancel]
  refine ⟨v,pub,src,s,t,fs,?_,limit,stage,clean,paid_cut call (run.wire.channels _ he).1 paid⟩
  rw [num]
  exact call

#print axioms protect
#print axioms Execution.at_paid
end FormLang.Architecture.ServiceResident
