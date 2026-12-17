import FormLang.Architecture.ServiceResidentEchoFields

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {w : Reader} {c : Core} {n : Nat}

theorem Reader.move_nil (w : Reader) (c : Core) : w.move c [] = c := by cases w <;> rfl

theorem Reader.move_cons (w : Reader) (c : Core) (a : UInt8) (bs : List UInt8) :
    w.move c (a::bs) = w.move (w.move c [a]) bs := by
  cases w <;> simp only [Reader.move, Reader.addr, List.length_cons, List.length_nil, fill,
    Nat.add_assoc, Nat.add_comm 1]

theorem Cursor.next (h : Cursor w c (n+1)) (a : UInt8) : Cursor w (w.move c [a]) n := by
  have same := h.stop
  cases w with
  | nonce =>
    obtain ⟨lo,hi⟩ := h.inlineN rfl
    change c.si = c.di + (n+1) at same
    refine ⟨h.text.put (by show c.di < 0x11e000; omega) a,?_,?_,by intro h; contradiction⟩
    · change c.si = c.di+1+n; omega
    · intro; change 0x11afd0 ≤ c.di+1 ∧ c.di+1+n ≤ 0x11afd8; omega
  | sub =>
    obtain ⟨mode,range⟩ := h.sub rfl
    change c.r12 = c.bp + (n+1) at same
    refine ⟨h.text.put (by show c.bp < 0x11e000; omega) a,?_,by intro h; contradiction,?_⟩
    · change c.r12 = c.bp+1+n; omega
    · intro; refine ⟨mode,?_⟩
      change (0x11afd8 ≤ c.bp+1 ∧ c.bp+1+n ≤ 0x11afe0) ∨
        (0x11afcb ≤ c.bp+1 ∧ c.bp+1+n ≤ 0x11afcc); omega

theorem Ready.spill (h : Ready c) (f : Field) : Text (f.spill c).m.mem :=
  ((h.text.word (by show 0x11af88 < 0x11e000; decide) f.ret).word
    (by show 0x11af78 < 0x11e000; decide) c.r12).word
    (by show 0x11af70 < 0x11e000; decide) c.bp

theorem Ready.cursor (h : Ready c) (f : Field) : Cursor f.reader (f.beginRead c) f.size := by
  cases f with
  | nonce => exact ⟨h.text,rfl,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,by intro a; contradiction⟩
  | number => exact ⟨h.spill .number,rfl,by intro a; contradiction,fun _ => ⟨rfl,Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩⟩
  | owner => exact ⟨h.spill .owner,rfl,by intro a; contradiction,fun _ => ⟨rfl,Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩⟩⟩

#print axioms Reader.move_nil
#print axioms Reader.move_cons
#print axioms Cursor.next
#print axioms Ready.spill
#print axioms Ready.cursor

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
