import FormLang.Architecture.ServiceResidentPrimeProject

/-! Feed the executed CALL slot and GP page to the two existing projections.
The early path retains only normalized caller and stack state. The online
path adds the header and callee spills to the executed RAM, without a fresh
CALL or table install. Neither projection asserts a full C register file. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64 Sys.KResident

def arrive (x : XSt) (u : S) : XSt :=
  let w := {x with m := {x.m with reg := fun q => x.r q % W64, mem := u.mem}}
  w.set RSP u.sp

def resumed (x : XSt) (u : S) (h : Header) : XSt :=
  Prologue.spills (BootBank.start {x with m := {x.m with mem := u.mem}} h)

theorem early (x : XSt) (stack : x.r RSP = 0x11b020) :
    ServiceResident.Abort.Early.entry x = arrive x (finish (start x)) := by
  have eq := (entry x stack).symm
  unfold ServiceResident.Abort.Early.entry at eq ⊢
  rw [Scheduler.install_form _ _ eq, stack]
  rfl

theorem outside (x : XSt) (stack : x.r RSP = 0x11b020) (a : Nat) (gp : ¬Scheduler.GP a) :
    (finish (start x)).mem a = Return.callMem x a := by
  rw [entry x stack, ServiceResident.Abort.Early.entry, Scheduler.install_frame _ _ gp]
  rfl

theorem return_slot (x : XSt) (stack : x.r RSP = 0x11b020) :
    (finish (start x)).mem 0x11b018 = 0x1003da :=
  (outside x stack _ (by unfold Scheduler.GP; omega)).trans (Return.call stack).2.2.1

private theorem off_gp (x : XSt) (u : S) (slot : u.mem 0x11b018 = 0x1003da)
    (same : ∀ a, ¬Scheduler.GP a → a ≠ 0x11b018 → u.mem a = x.m.mem a)
    {h : Header} (valid : h.Valid) (a : Nat) (gp : ¬Scheduler.GP a) :
    (Controller.start x h).m.mem a = (resumed x u h).m.mem a := by
  rw [Controller.start, Scheduler.install_frame _ _ gp, Prologue.save, resumed]
  refine Prologue.spills_congr ?_ a ?_
  · rfl
  change Return.callMem (Prologue.top (BootBank.start x h)) a = _
  have sp : (Prologue.top (BootBank.start x h)).r RSP = 0x11b020 := rfl
  by_cases ra : a = 0x11b018
  · subst a
    rw [(Return.call sp).2.2.1, BootBank.project_frame valid _ _ (by decide) (by decide)]
    exact slot.symm
  rw [(Return.call sp).2.2.2 _ ra]
  apply BootBank.start_congr
  exact (same a gp ra).symm

private theorem from_words (x : XSt) (u : S) (h : Header)
    (eq : ∀ a, (Controller.start x h).m.mem a = (resumed x u h).m.mem a) :
    Controller.start x h = resumed x u h := by
  have shape (z : XSt) : Prologue.spills z = {z with m := {z.m with mem := (Prologue.spills z).m.mem}} := rfl
  have e := Scheduler.install_form (Prologue.save (BootBank.start x h)) (resumed x u h).m.mem (funext eq)
  refine e.trans ?_
  unfold Prologue.save resumed
  rw [shape, shape (BootBank.start _ _)]
  rfl

private theorem on_gp (x : XSt) (u : S) {h : Header} (valid : h.Valid) (a : Nat)
    (gp : Scheduler.GP a) : (resumed x u h).m.mem a = u.mem a := by
  let z := {x with m := {x.m with mem := u.mem}}
  have sp : (BootBank.start z h).r RSP = 0x11af90 := rfl
  unfold Scheduler.GP at gp
  change (Prologue.spills (BootBank.start z h)).m.mem a = z.m.mem a
  rw [Prologue.spills_frame sp _ (by omega), BootBank.project_frame valid _ _ (by omega) (by omega)]

theorem continued {ram x} (b : Startup.Armed ram x) {h : Header} (valid : h.Valid) :
    Controller.start x h = resumed x (finish (start x)) h := by
  apply from_words
  intro a
  by_cases gp : Scheduler.GP a
  · exact (online b valid a gp).symm.trans (on_gp x _ valid a gp).symm
  exact off_gp x _ (return_slot x b.stack) (fun c g n =>
    (outside x b.stack c g).trans ((Return.call b.stack).2.2.2 _ n)) valid a gp

#print axioms early
#print axioms outside
#print axioms return_slot
#print axioms continued
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
