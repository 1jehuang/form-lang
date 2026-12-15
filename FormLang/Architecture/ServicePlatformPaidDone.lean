import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformDone
import FormLang.Architecture.ServicePlatformSettleReady

namespace FormLang.Architecture.ServicePlatformPaidDone
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open BootSerialReturn (S Within)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFinalRun (End)
open ServicePlatformSettleDispatch (Sent dest)
open ServicePlatformSettleStep (atPC)
open ServicePortLog (writes)

/-- Execute DONE from B's dispatched CPU on the original two-row read schedule. -/
theorem banner {B j n l f₂ g₂ : Nat} {lsr : Nat → Nat}
    {x v s yA oldA zr b yB oldB vB zB : XSt} {a e : Event} {t u : S} {r : Sys.KAdmission.Mem}
    (p : ServiceRun.Pair staged B lsr) (w : Within B lsr) (io : ServicePlatformConsole.Console p j)
    (done : ServicePlatformExitTail.Done p x v s a t n yA oldA)
    (finish : ServicePlatformFinalTail.Done p zr a b e u l yB oldB)
    (two : Sent (fun q => lsr (p.a.t.reads+q)) e.ram (ServicePlatformFinalGate.handler b e)
      u l true yB vB zB r f₂ g₂)
    (link : ServicePlatformFinalText.Linked (byte (output zB))) (replies : List ServiceDma.Reply) :
    ∃ out, ServicePlatformDone.Report p j
      (⟨atPC t (output zr) (dest false),atPC u (output zB) (dest true),output zB,replies⟩ : End) out := by
  obtain ⟨_,_,_,pair,_⟩ := two.settled.calls
  have ready := ServicePlatformSettleReady.ready two.settled.trace pair
  refine ServicePlatformDone.execute_at p w
    ⟨ServicePlatformDoneEntry.dispatch ready two.branch,link,?_⟩ two.next
    (ServicePlatformFinalConsole.checked p w io done.matchesRow finish.matchesRow) ?_
    (show t.reads + u.reads = _ by rw [done.matchesReads, finish.matchesReads])
  · intro ev mem
    exact (List.mem_append.mp mem).elim (done.report.ports ev) (finish.report.ports ev)
  · change ServicePlatformQueue.cursor lsr B 0 (writes t.log ++ writes u.log) = some (t.reads + u.reads)
    have second := ServicePlatformQueue.shift lsr B p.a.t.reads 0 (writes u.log)
    rw [Nat.add_zero, finish.cursor] at second
    rw [ServicePlatformQueue.append, done.cursor, Option.bind_some, done.matchesReads, second]
    rfl

#print axioms banner
end FormLang.Architecture.ServicePlatformPaidDone
