import FormLang.Architecture.ServiceResidentPacketCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- All reads are non-destructive, and only the eight named scratch GPRs
can change before either row rejection or transfer to the epoch reader. -/
structure Frame (x y : XSt) : Prop where
  mem : y.m.mem = x.m.mem
  regs : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 10 → r ≠ 11 → y.r r = x.r r

private theorem keepRead (x : XSt) (a r : Nat) : (readByte x r a).m.mem = x.m.mem := rfl
private theorem keepSeq (x : XSt) (a : Nat) :
    (Gate.cmp (touch x a) (x.m.mem a % 2^64) (2^64-1)).m.mem = x.m.mem := rfl

private theorem actFrame (s : S) (k : Nat) (o : Op) : Frame s.cpu (act o k s).cpu := by
  constructor
  · cases o
    case serial => exact keepSeq s.cpu (seqAddr (s.pc+k))
    case tag => exact keepRead s.cpu (atReg s.cpu 1 0x11c100) 6
    case high => exact keepRead s.cpu (atReg s.cpu 1 0x11c102) 0
    case low => exact keepRead s.cpu (atReg s.cpu 1 0x11c101) 1
    case sizeHi => exact keepRead s.cpu (atReg s.cpu 8 0x11c10e) 7
    case sizeLo => exact keepRead s.cpu (atReg s.cpu 8 0x11c10d) 8
    case readMode => exact keepRead s.cpu (atReg s.cpu 1 8) 8
    all_goals rfl
  intro r h0 h1 h2 h6 h7 h8 h10 h11
  cases o <;> simp only [act,readByte,Gate.cmp,XSt.set,XSt.r,X86.upd,touch,
    ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h6,
    ite_eq_right h7,ite_eq_right h8,ite_eq_right h10,ite_eq_right h11]

private theorem stepFrame {s t : S} (h : step s = some t) : Frame s.cpu t.cpu := by
  unfold step at h
  split at h
  · contradiction
  cases e : fetch s.cpu.m.mem s.pc with
  | none => rw [e] at h; contradiction
  | some p =>
    obtain ⟨o,k⟩ := p
    rw [e] at h
    have eq : act o k s = t := Option.some.inj h
    rw [← eq]; exact actFrame s k o

theorem Trail.frame {i n s t} (p : Trail i n s t) : Frame s.cpu t.cpu := by
  induction n generalizing s with
  | zero => rw [show s = t from p]; exact ⟨rfl,fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨_,v,h,rest⟩ := p
    have a := stepFrame h
    have b := ih rest
    exact ⟨b.mem.trans a.mem,fun r h0 h1 h2 h6 h7 h8 h10 h11 =>
      (b.regs r h0 h1 h2 h6 h7 h8 h10 h11).trans (a.regs r h0 h1 h2 h6 h7 h8 h10 h11)⟩

theorem Frame.index {x y} (f : Frame x y) : y.r 5 = x.r 5 :=
  f.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms Trail.frame
#print axioms Frame.index

end FormLang.Architecture.ServiceResidentWitnessElf.Packet