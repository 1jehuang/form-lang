import FormLang.Architecture.ServiceResidentIssueRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)
open Admission (Decision)

/-- Clock from the epoch comparison to slot clearance or code staging.
A mismatched ticket never reads the balance. Cancellation precedes the
fuel check. Equality of fuel and length is a successful purchase. -/
def cost (a : Account) (q : Request) :=
  if q.epoch = 2^64-1 then 4
  else if q.epoch ≠ a.epoch then 7
  else if q.cancel then 11
  else if a.fuel < q.code.length then 12
  else 14

def charge (a : Account) : Option Request → Nat
  | none => 2
  | some q => 69 + cost a q

def target : Decision → Nat
  | .run _ => 0x11e6cb
  | _ => 0x11e80a

/-- Status and mode are the response live-ins on the early path. For a
paid request, RAX and RSI contain exactly the new account words. -/
def Reply (y : XSt) (a : Account) : Decision → Prop
  | .reject => y.r 6 = 0 ∧ y.r 8 = 0
  | .cancel => y.r 6 = 1 ∧ y.r 8 = 0
  | .run q => y.r 0 = a.epoch+1 ∧ y.r 6 = a.fuel-q.code.length ∧ y.r 8 = 0

/-- On success the first bank store is visible before the second. -/
def writes (mem : Prime.Mem) (i : Nat) (a : Account) : Decision → Prime.Mem
  | .reject => mem
  | .cancel => X86.upd mem (0x11b800+16*i) (a.epoch+1)
  | .run q => X86.upd (X86.upd mem (0x11b800+16*i) (a.epoch+1))
      (0x11b808+16*i) (a.fuel-q.code.length)

def spill (mem : Prime.Mem) (i : Nat) := X86.upd (X86.upd mem 0x11af98 0) 0x11afa0 i

theorem terminal (d : Decision) : exit (target d) := by cases d <;> simp [target,exit]

theorem debit {x : XSt} (i : Nat) (d : Decision) :
    writes x.m.mem i (account bankLayout x i) d = (Admission.debit bankLayout x i d).m.mem := by
  cases d <;> rfl

theorem address {x : XSt} {i : Nat} (hi : i < 16) (dx : x.r 2 = 16*i) :
    epochPtr x = 0x11b800 + 16*i ∧ fuelPtr x = 0x11b808 + 16*i := by
  simp only [epochPtr,fuelPtr,dx]
  constructor <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

#print axioms terminal
#print axioms debit
#print axioms address

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
