import FormLang.Architecture.ServiceResidentInterleave
import FormLang.Architecture.ServiceResidentSubmitLoaded
import FormLang.Architecture.ServiceResidentSubmitSplit
import FormLang.Architecture.ServiceResidentSubmitPortStart
import FormLang.Architecture.ServiceResidentSubmitWire
import FormLang.Architecture.ServiceResidentSubmitRate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)

/-- All premises for the first packet scan other than the instruction
text. In particular these supply the real port and mask operands. -/
structure Opening (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (b : Batch)
    (st d : Status) (s : S) (j : Nat) : Prop where
  ready : Enroll.Prepared ram x h s
  valid : b.Valid h h.start
  pc : s.pc = 0x11e4c0
  cx : s.cx = 0
  bx : s.bx = 0x3fd
  data : s.r12 = 0x3f8
  bp : s.bp = b.mask
  mask : s.base.r 13 = b.mask
  index : s.rx = h.bytes.length+2
  status : Walk st s.reads (receive (packets b.packets)) j true (receive (packets b.packets))
  input : ServiceResident.Raw.Follows d s.rx (receive (packets b.packets))

variable {ram x h b st d s j}

theorem Opening.load (a : Opening ram x h b st d s j) (t : Text s.base.m.mem) :
    ∃ y v, Loaded ram x h b st d s j y v :=
  Submit.load a.ready a.valid t a.pc a.cx a.bx a.data a.bp a.mask a.status a.input

theorem Opening.move (a : Opening ram x h b st d s j) {m : BootByteWalk.Bytes}
    (live : ServiceResidentPages.Ready resident m) : Opening ram x h b st d (overlay m s) j :=
  ⟨Done.Bus.prepared_overlay a.ready live,a.valid,a.pc,a.cx,a.bx,a.data,a.bp,a.mask,a.index,a.status,a.input⟩

/-- Derive the input to the slot loop by cutting the *same* successful
serial receipt, leaving response publication and all later turns intact. -/
theorem opening {f tail m xs n u bs} {t : Stream.Trace} {p lo hi irq v}
    (a : Done.Bus.Search ram x f st (offered t.input tail) j h (b::bs) t u n p lo hi)
    (verified : Verified h m xs u n (b::bs) t)
    (en : Mask.Enough irq p.reads (lo-p.reads-1))
    (c : Mask.Continued ram x f st (offered t.input tail) j h (b::bs) t u n p lo hi irq v) :
    ∃ k, Opening ram x h b st (offered t.input tail) v k ∧ Walk st k (rest h b bs) j true (rest h b bs) := by
  obtain ⟨k,status,suffix⟩ := Submit.split c.suffix
  obtain ⟨ok,src⟩ := wire verified.run tail
  obtain ⟨bx,data⟩ := ports a.check en c
  have index := c.selected.count.trans (congrArg (· + 2) a.header.start.rx)
  rw [← index] at src
  exact ⟨k,⟨c.selected.prepared a.header.start.installed c.run.path,ok,c.branch,c.selected.cx,
    bx,data,c.selected.bp.trans a.check.mask,c.chosen,index,status,src⟩,suffix⟩

#print axioms Opening.load
#print axioms Opening.move
#print axioms opening

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
