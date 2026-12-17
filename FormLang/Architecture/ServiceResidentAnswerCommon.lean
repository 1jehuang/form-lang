import FormLang.Architecture.ServiceResidentAnswerPairs
import FormLang.Architecture.ServiceResidentAnswerSetup
import FormLang.Architecture.ServiceResidentAnswerSerial
import FormLang.Architecture.ServiceResidentAnswerPublication

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- The first flag store and the 270 byte stores following it. No store
has been inserted for a final incomplete pair or for alignment. -/
theorem common {i : Nat} {x : XSt} (t : Text x.m.mem) (hi : i < 16) (owner : x.r 5 = i) :
    ∃ u : XSt, Slice i 0 680 ⟨0x11e80a,x⟩ ⟨0x11e840,u⟩ ∧ Text u.m.mem := by
  obtain ⟨y,a,c⟩ := setup t hi owner
  obtain ⟨v,b,d⟩ := pairs hi c 135 (by decide)
  exact ⟨v,a.join b,d.text⟩

/-- Live publication is the pre-send boundary for every response. It
postdominates clearing the entire packed record, not just its valid prefix. -/
theorem publish {b : XSt} {e : Entry} (h : Ready b e) : ∃ v, Publication b e v := by
  have text := attached h.code
  obtain ⟨a,head,mem,idx,enc⟩ := guard (i := e.frame.owner) text h.reply
  obtain ⟨u,slots,next⟩ := common (x := a) (mem.symm ▸ text) h.small (idx.trans h.owner)
  obtain ⟨endMem,tag,value⟩ := slots.out (b := b) mem
  have done : u.m.mem = (clear b e.frame.owner).m.mem := endMem.trans full
  obtain ⟨v,last,finalMem,same,_⟩ := serial next done
  exact ⟨v,h,head.join (slots.trail.join last),⟨a,u,head,mem,enc,slots,done,last⟩,
    finalMem,(same 6).trans (tag.trans enc.1),(same 8).trans (value.trans enc.2)⟩

#print axioms common
#print axioms publish

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
