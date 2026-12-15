import FormLang.Architecture.ServicePlatformDoneStep
import FormLang.Architecture.ServicePlatformDoneEntry
import FormLang.Architecture.ServicePlatformFinalReply

namespace FormLang.Architecture.ServicePlatformDoneLive
open Backend.X64 BootSerialReturn
open ServicePlatformInitBytes (byte)
open ServicePlatformFinalRun (End)
open ServicePlatformDoneEntry (Ready)
open ServicePlatformFinalText (Linked)

/-- Start where the actual test branched. The device read counter and
port history continue after both rows. No reset of the UART between them. -/
def start (r : End) : S :=
  ⟨r.cpu,if r.cpu.zf then BootCallSite.service.donePC else BootCallSite.service.resumePC,
    r.first.reads+r.second.reads,r.first.log ++ r.second.log⟩

structure Live (s : S) : Prop where
  ready : Ready s.x
  text : Linked (byte s.x)
  uart : Uart s

def Off (s t : S) := ∀ a, a ≠ BootWrapped.stack true → t.x.m.mem a = s.x.m.mem a

variable {s t u : S}

theorem Off.refl (s : S) : Off s s := fun _ _ => rfl

theorem Off.trans (a : Off s t) (b : Off t u) : Off s u :=
  fun j hj => (b j hj).trans (a j hj)

theorem Off.byte_eq (h : Off s t) (a : Nat)
    (sep : a < BootWrapped.stack true ∨ BootWrapped.stack true + 8 ≤ a) :
    byte t.x a = byte s.x a := by
  unfold byte
  rw [h _ (by omega)]

theorem Live.transfer (h : Live s) (r : Ready t.x) (o : Off s t) (u : Uart t) : Live t :=
  ⟨r,ServicePlatformDoneImage.call h.text o,u⟩

theorem initial {ram x scratch gf retire B lsr k j schedule last tenant r}
    {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}
    (h : ServicePlatformFinal.Complete ram x scratch gf retire p k j schedule last tenant r) :
    Live (start r) ∧ (start r).pc = 0x101044 ∧
    ServicePortLog.writes (start r).log = ServicePlatformFinalReply.rows r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,_,gate,done,cpu⟩ := h.chain
  refine ⟨⟨?_,h.code,?_⟩,h.next,?_⟩
  · change Ready r.cpu
    rw [cpu]
    exact ServicePlatformDoneEntry.ready gate done
  · intro e mem
    exact (List.mem_append.mp mem).elim (first.report.ports e) (done.report.ports e)
  · simp [start,ServicePortLog.writes,ServicePlatformFinalReply.rows]

#print axioms Off.refl
#print axioms Off.trans
#print axioms Off.byte_eq
#print axioms Live.transfer
#print axioms initial
end FormLang.Architecture.ServicePlatformDoneLive
