import FormLang.Architecture.ServiceResidentEchoRun
import FormLang.Architecture.ServiceResidentEchoPoll
import FormLang.Architecture.ServiceResidentEchoKeep
import FormLang.Architecture.ServiceResidentEchoFill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- A segment from any volatile operands. A read status and a UART data
byte have independent absolute cursors. -/
def At (st d : Status) (n : Nat) (c : Core) (pc i r : Nat) (b : Core) (q j l : Nat) : Prop :=
  ∀ ax cx dx z, ∃ a f e g, Trail st d n (point c pc i r ax cx dx z) (point b q j l a f e g)

theorem At.join {st d n k c b v p i r q j l t m h}
    (a : At st d n c p i r b q j l) (e : At st d k b q j l v t m h) :
    At st d (n+k) c p i r v t m h := by
  intro ax cx dx z
  obtain ⟨a₁,f₁,e₁,g₁,s⟩ := a ax cx dx z
  obtain ⟨a₂,f₂,e₂,g₂,t⟩ := e a₁ f₁ e₁ g₁
  exact ⟨a₂,f₂,e₂,g₂,s.join t⟩

theorem At.idle (st d : Status) (c : Core) (pc i r : Nat) : At st d 0 c pc i r c pc i r :=
  fun ax cx dx z => ⟨ax,cx,dx,z,rfl⟩

/-- During a poll the counter survives but no data is consumed. -/
def PollAt (st d : Status) (n : Nat) (c : Core) (pc i r cx target j cy : Nat) : Prop :=
  ∀ ax dx z, ∃ a e g, Trail st d n (point c pc i r ax cx dx z) (point c target j r a cy e g)

theorem PollAt.join {st d n k c p i r cx q j cy t m cz}
    (a : PollAt st d n c p i r cx q j cy) (e : PollAt st d k c q j r cy t m cz) :
    PollAt st d (n+k) c p i r cx t m cz := by
  intro ax dx z
  obtain ⟨a₁,e₁,g₁,s⟩ := a ax dx z
  obtain ⟨a₂,e₂,g₂,t⟩ := e a₁ e₁ g₁
  exact ⟨a₂,e₂,g₂,s.join t⟩

theorem At.of_poll {st d n c p i r t m}
    (a : ∀ cx, ∃ cy, PollAt st d n c p i r cx t m cy) : At st d n c p i r c t m r := by
  intro ax cx dx z
  obtain ⟨cy,run⟩ := a cx
  obtain ⟨a,e,g,b⟩ := run ax dx z
  exact ⟨a,cy,e,g,b⟩

/-- The three polling sites have identical line tests, but different error
and retry PCs. Only the first quiet test in the subroutine parses the mode. -/
inductive Check where
  | nonce | first | retry
  deriving DecidableEq

def Check.pc : Check → Nat
  | .nonce => 0x11ea4f | .first => 0x11e0dc | .retry => 0x11e0f8

def Check.hit : Check → Nat
  | .nonce => 0x11ea82 | _ => 0x11e138

def Check.quiet : Check → Nat
  | .nonce => 0x11ea46 | .first => 0x11e0ea | .retry => 0x11e106

def Check.bad : Check → Nat
  | .nonce => 0x11e77c | _ => 0x11e10b

inductive Reader where
  | nonce | sub
  deriving DecidableEq

def Reader.beginPC : Reader → Nat
  | .nonce => 0x11ea3b | .sub => 0x11e0dc

def Reader.readPC : Reader → Nat
  | .nonce => 0x11ea82 | .sub => 0x11e138

def Reader.donePC : Reader → Nat
  | .nonce => 0x11ea94 | .sub => 0x11e14c

def Reader.failPC : Reader → Nat
  | .nonce => 0x11e77c | .sub => 0x11e10b

def Reader.head (w : Reader) (n : Nat) := if n = 0 then w.donePC else w.beginPC

def Reader.addr (w : Reader) (c : Core) : Nat := match w with
  | .nonce => c.di | .sub => c.bp

def Reader.limit (w : Reader) (c : Core) : Nat := match w with
  | .nonce => c.si | .sub => c.r12

def Reader.move (w : Reader) (c : Core) (bs : List UInt8) : Core :=
  let base := fill c.base (w.addr c) bs
  match w with
  | .nonce => {c with base, di := c.di+bs.length}
  | .sub => {c with base, bp := c.bp+bs.length}

def Reader.ticks : Reader → Nat
  | .nonce => 6 | .sub => 7

def Reader.poll (w : Reader) (st : Status) (i j : Nat) (ok : Bool) : Nat := match w with
  | .nonce => Transmit.pulse st i j ok | .sub => span st i j ok

structure Cursor (w : Reader) (c : Core) (n : Nat) : Prop where
  text : Text c.base.m.mem
  stop : w.limit c = w.addr c + n
  inlineN : w = .nonce → 0x11afd0 ≤ c.di ∧ c.di+n ≤ 0x11afd8
  sub : w = .sub → c.si = 0 ∧ ((0x11afd8 ≤ c.bp ∧ c.bp+n ≤ 0x11afe0) ∨
    (0x11afcb ≤ c.bp ∧ c.bp+n ≤ 0x11afcc))

#print axioms At.join
#print axioms At.idle
#print axioms PollAt.join
#print axioms At.of_poll
#print axioms Cursor

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
