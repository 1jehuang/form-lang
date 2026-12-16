import FormLang.Architecture.ServiceResidentPacketEntry
import FormLang.Architecture.ServiceResidentPacketArithmetic
import FormLang.Architecture.ServiceResidentPacketParse

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- Instruction count and first exit in the general physical projection. -/
def ticks (x : XSt) (i : Nat) :=
  if x.m.mem 0x11b400 = 2^64-1 then 2
  else if tag x i ≠ 1 then 7
  else if ¬sized (count x i) then 15
  else if size x i ≠ count x i - 12 then 24
  else 27

def target (x : XSt) (i : Nat) :=
  if x.m.mem 0x11b400 = 2^64-1 then 0x11e77c
  else if valid x i then 0x11e63a else 0x11e805

/-- A scheduled tagged row always has sequence room. A short length rejects
before reading the embedded size. An invalid mode still pays for its test. -/
def charge (f : Sys.KServiceSession.Frame) :=
  let n := f.packet.length
  if n < 12 then 15
  else if (f.packet[10]?.getD 0).toNat + 256*(f.packet[11]?.getD 0).toNat ≠ n-12 then 24
  else 27

def bill (es : List Sys.KResident.Entry) := (es.map fun e => charge e.frame).sum

theorem terminal (x : XSt) (i : Nat) : exit (target x i) := by
  unfold target exit
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (.inr rfl)
  · exact Or.inr (.inl rfl)

#print axioms terminal
#print axioms charge

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
