import FormLang.Architecture.ServiceResidentBusAct
import FormLang.Architecture.ServiceResidentDmaRun

/-! One byte-addressed memory shared by the modeled CPU, checked requests, and
resident page walks. A pulse is a whole request, a complete walk (even on
fault), or one scrub step including at most one REP iteration. No other
writer or access is admitted. There is no fairness, cache, or timing model. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe (erase)
open ServiceResidentWipe.Scrub
open ServiceResidentDma (Event)
open Hardware.ServiceDma (Reply)

/-- A probe can return a reading or fail. Its inputs include the qword
actually present in RAM. With faithful observations this is the live CPU. -/
abbrev Sense := Nat → Nat → Option Nat

def faithful : Sense := fun _ v => some v

def sample (f : Sense) (m : Bytes) (a : Nat) := f a (BootByteWalk.word m a)

def reader (f : Sense) (m : Bytes) : Reader := fun ws => sample f (ram m ws)

theorem live_reader (m : Bytes) : reader faithful m = live m := rfl

inductive Pulse where
  | cpu
  | io (e : Event)

def ticks : List Pulse → Nat
  | [] => 0
  | .cpu :: s => ticks s + 1
  | .io _ :: s => ticks s

def events : List Pulse → List Event
  | [] => []
  | .cpu :: s => events s
  | .io e :: s => e :: events s

/-- Fetch and read from the same current memory. Commit only this
instruction's stores, never replaying the log into the current memory. -/
def fire (f : Sense) (s : S) (m : Bytes) : Option (S × Bytes) := do
  let (op,len) ← fetch m s.pc
  let u ← act (fun _ => sample f m) op len s
  return (u, erase (delta op s) m)

abbrev Result := S × Bytes × List Reply

def run (b : ByteArray) (f : Sense) : List Pulse → S → Bytes → Option Result
  | [], s, m => some (s, m, [])
  | .cpu :: q, s, m => do
    let (u,n) ← fire f s m
    run b f q u n
  | .io e :: q, s, m => do
    let a := ServiceResidentDma.run b [e] m
    let (u,n,rs) ← run b f q s a.1
    return (u, n, a.2 ++ rs)

#print axioms live_reader
end FormLang.Architecture.ServiceResidentBus
