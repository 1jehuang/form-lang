import FormLang.Architecture.ServicePilotTickMemory
import FormLang.Architecture.ServicePilotTickAccess

namespace FormLang.Architecture.ServicePilotTickRet
open Backend.X64 Sys.KInvoke Sys.KService Sys.KBootPages
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLoadedText (decodeAt ingress)
open ServicePilotGuestDecode (leave interrupt decodeInt)
open ServicePilotLiveDecode (bytes Text)
open Guest.Low.Wrapper (response)

structure Exit (ram : BootByteWalk.Bytes) (q : Request) (x : XSt) : Prop where
  ret : decodeAt (bytes x) 0x2001a1 = some (.ret,1)
  target : Guest.RetAccess.destination x = some 0x200005
  fetched : ServicePilotOneLoad.Fetch (load pilot ram) (leave x)
  decoded : decodeInt (ingress (bytes (leave x))) (Guest.RetAccess.destination x) = some (129,0x200007)
  int : interrupt pilot x = some (129,0x200007)
  ready : BootCacheWalk.Ready pilot .a (leave x).m
  stack : (leave x).r RSP = 0x205000
  answer : response (leave x) = (engine q.input q.code).elim .invalid Response.result
  canonical : ((leave x).r 0 = 0 ∧ (leave x).r 2 = 0) ∨
    ((leave x).r 0 = 1 ∧ (leave x).r 2 < 256)

/-- A stack miss may update page tables, but not the translated return word. -/
private theorem destination {x : XSt} (r : BootCacheWalk.Ready pilot .a x.m)
    (ok : ServicePilotTickPages.Valid x.m.tlb) (key : x.m.pkru = 0)
    (sp : x.r RSP = 0x204ff8) (word : x.m.mem 0x108ff8 = 0x200005) :
    Guest.RetAccess.destination x = some 0x200005 := by
  have tr : (X86.xlate x.m 0x204ff8 false).1 = some 0x108ff8 :=
    (ServicePilotTickPages.stack_cached r ok key (v := 0x204ff8) (by decide) (by decide) false).1
  have mem := (ServicePilotTickMemory.frame r 0x204ff8 false 0x108ff8
    (by intro t; cases t <;> unfold ServicePilotDenied.TableByte <;> decide)).trans word
  rw [Guest.RetAccess.destination, sp]
  generalize X86.xlate x.m 0x204ff8 false = u at tr mem ⊢
  rcases u with ⟨_ | p, tlb, cost, m⟩
  · cases tr
  · cases tr
    exact congrArg some mem

theorem run {ram q g z x n} (ref : ServicePilotGuestDecode.Run pilot q g z n)
    (a : ServicePilotTickUser.Agrees z x) (r : BootCacheWalk.Ready pilot .a x.m)
    (ok : ServicePilotTickPages.Valid x.m.tlb) (key : x.m.pkru = 0)
    (text : Text (load pilot ram) x)
    (same : ∀ t p, privateByte t p → x.m.mem p = z.m.mem p) : Exit ram q x := by
  have sp : x.r RSP = 0x204ff8 := (a.regs RSP (by decide)).trans ref.returned.stack
  have target := destination r ok key sp ((same .a 0x108ff8 (by unfold privateByte; decide)).trans ref.word)
  have ready : BootCacheWalk.Ready pilot .a (leave x).m := ServicePilotGprRestore.ready_withReg r _
  have post : Text (load pilot ram) (leave x) := text
  have loaded := ServicePilotLoadedText.loaded ram ref
  have ax : (leave x).r 0 = (leave z).r 0 := a.regs 0 (by decide)
  have dx : (leave x).r 2 = (leave z).r 2 := a.regs 2 (by decide)
  refine ⟨(text.decode_eq (by decide)).trans loaded.ret, target,
    ServicePilotOneLoad.fetch post (ServicePilotTickPages.text ready ok), ?_, ?_, ready, ?_, ?_, ?_⟩
  · rw [post.ingress_eq, target, ← ref.target]; exact loaded.int
  · rw [interrupt, target, ← ref.target]; exact ref.int
  · change x.r RSP + 8 = _
    rw [sp]
  · rw [response, ax, dx]; exact ref.answer
  · rw [ax, dx]; exact ref.canonical

#print axioms run
end FormLang.Architecture.ServicePilotTickRet
