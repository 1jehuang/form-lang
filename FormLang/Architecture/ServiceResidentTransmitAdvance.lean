import FormLang.Architecture.ServiceResidentTransmitCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {v : XSt} {c : Core} {w : Field} {k : Nat}

theorem begin_field (w : Field) (r : Ready v c) (a : Args v c w.start) :
    Cursor w v (init w v c) 0 := by
  cases w <;> refine ⟨⟨r.mem,r.regs,r.text,r.ports,r.small⟩,?_⟩
  · exact ⟨rfl,a⟩
  · exact ⟨rfl,a⟩
  · exact a
  · exact a
  · exact a
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem Cursor.wait (r : Cursor w v c k) (n : Nat) : Cursor w v (attempted w c n) k := by
  cases w <;> exact ⟨⟨r.mem,r.regs,r.text,r.ports,r.small⟩,r.pos⟩

theorem Cursor.next (r : Cursor w v c k) (b : UInt8) : Cursor w v (wrote w c b) (k+1) := by
  cases w <;> refine ⟨⟨r.mem,r.regs,r.text,r.ports,r.small⟩,?_⟩
  · exact ⟨congrArg Nat.succ r.pos.1,r.pos.2⟩
  · exact ⟨congrArg Nat.succ r.pos.1,r.pos.2⟩
  · exact r.pos
  · exact r.pos
  · exact r.pos
  · exact ⟨congrArg Nat.succ r.pos.1,r.pos.2⟩
  · exact ⟨congrArg Nat.succ r.pos.1,r.pos.2⟩

theorem Cursor.after (r : Cursor w v c k) : Args v c w.next := by
  cases w with
  | nonce | number => exact r.pos.2
  | owner => exact r.pos
  | tag => exact r.pos.2
  | value | fuel => trivial
  | epoch => exact r.pos.2.2

theorem init_sent (w : Field) (v : XSt) (c : Core) : (init w v c).sent = c.sent := by
  cases w <;> rfl

theorem attempted_sent (w : Field) (c : Core) (n : Nat) : (attempted w c n).sent = c.sent := by
  cases w <;> rfl

theorem wrote_sent (w : Field) (c : Core) (b : UInt8) : (wrote w c b).sent = c.sent ++ [b] := by
  cases w <;> rfl

#print axioms begin_field
#print axioms Cursor.wait
#print axioms Cursor.next
#print axioms Cursor.after
#print axioms init_sent
#print axioms attempted_sent
#print axioms wrote_sent

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
