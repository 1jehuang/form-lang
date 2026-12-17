import FormLang.Architecture.ServiceResidentEchoPlan
import FormLang.Architecture.ServiceResidentEchoClock
import FormLang.Architecture.ServiceResidentEchoReject
import FormLang.Architecture.ServiceResidentEchoCuts
import FormLang.Architecture.ServiceResidentEchoCausal
import FormLang.Architecture.ServiceResidentEchoClean

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- All operands come from the handoff CPU. The absolute input and status
cursors travel separately, and the existing wire prefix is not reset. -/
def source (v : XSt) (out : List UInt8) : Core := (initial v 0 0 out).toCore

def target (c : Core) (pass : Bool) :=
  if pass then destination (cleared c).mask else 0x11e77c

theorem exits (c : Core) (pass : Bool) : exit (target c pass) := by
  unfold target destination exit
  split
  · split <;> decide
  · decide

theorem target_fail (c : Core) (pass : Bool) :
    target c pass = 0x11e77c ↔ pass = false := by
  unfold target destination
  split <;> simp_all
  split <;> decide

structure Outcome (v : XSt) (st d : Status) (i r : Nat) (out : List UInt8)
    (j l : Nat) (pass : Bool) (n : Nat) (t : S) : Prop where
  plan : Plan st d (source v out) fields i r j l pass n
  path : Trail st d n (initial v i r out) t
  pc : t.pc = target (source v out) pass
  reads : t.reads = j
  rx : t.rx = l
  stack : t.sp = v.r RSP
  owner : t.bp = v.r 5
  port : t.r12 = v.r 12
  mask : t.mask = if pass then (cleared (source v out)).mask else v.r 13

variable {v st d i r out j l pass n t}

theorem Outcome.stop (h : Outcome v st d i r out j l pass n t) : exit t.pc := by
  rw [h.pc]; exact exits _ _

theorem Outcome.first (h : Outcome v st d i r out j l pass n t) (k : Nat) :
    (run st d k (initial v i r out) ≠ none ↔ k ≤ n) ∧
    ((∃ b, run st d k (initial v i r out) = some b ∧ exit b.pc) ↔ k = n) ∧
    ∀ b, run st d k (initial v i r out) = some b →
      Trail st d k (initial v i r out) b ∧ Trail st d (n-k) b t :=
  h.path.first h.stop k

#print axioms exits
#print axioms target_fail
#print axioms Outcome.stop
#print axioms Outcome.first

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
