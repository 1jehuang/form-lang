import FormLang.Architecture.ServiceResidentAbort
import FormLang.Architecture.ServiceResidentAbortCapture
import FormLang.Architecture.ServiceResidentAbortCause
import FormLang.Architecture.ServiceResidentAbortExchange
import FormLang.Architecture.ServiceResidentAbortOffsets
import FormLang.Architecture.ServiceResidentAbortPorts

/-! A failed poll is not a transferred byte. Locate it in the physical
publication before advancing that owner. A transmitted prefix need not
be a record. Only a completed record can produce a partial echo. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}

/-- Both cases use the actual publication memory. The second case also
identifies exactly the operations of the failed parsed turn. -/
def Partial (h : Header) (s : State) (b : Batch) (pre : List Entry) (e : Entry)
    (post : List Entry) (v : XSt) (xs : List Op) (op : Op) : Prop :=
  (∃ seen a left, Publish.record v e.frame.owner e.response = seen ++ a::left ∧
    xs = Traffic.exchange h.nonce pre ++ Traffic.send seen ∧ op = .tx a) ∨
  (∃ seen a left, Publish.ack v e.frame.owner = seen ++ a::left ∧ op = .rx a ∧
    let wire := pre.flatMap (Entry.ack h.nonce) ++ seen
    Wire h s b wire pre e post seen ∧ ops h s b wire = Traffic.intake b ++ xs)

structure Interrupted (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (es : List Entry) (s : State) (y : XSt) (k : Nat) (b : Batch) (xs : List Op)
    (op : Op) (pre : List Entry) (e : Entry) (post : List Entry) (v : XSt) : Prop where
  entries : (play s b).entries = pre ++ e::post
  state : Cut ram x f h es y b pre e post v
  index : xs.length / 52 = pre.length
  direction : op.transmit = decide (xs.length % 52 < 35)
  port : if xs.length % 52 < 43 then ∃ p ∈ Traffic.publicationSites,
    p.init = siteAt (xs.length % 52) ∧ p.tx = op.transmit ∧ p.fail = 0x77c ∧
    Traffic.verified (Traffic.read resident) p = true else ReaderPort (xs.length % 52)
  branch : Traffic.rel32 (Traffic.read resident) 0x77f = 0x450
  bytes : Partial h s b pre e post v xs op
  charged : Controller.Measured (Controller.start x h) (es ++ (pre ++ [e])) v
    (k + ((pre ++ [e]).map billed).sum)
  exact : k + ((pre ++ [e]).map billed).sum = ((es ++ (pre ++ [e])).map billed).sum
  zero : v.r 14 = 0
  finish : Shutdown x v v
  scratch : ∀ z, Locals v z → Shutdown x v z

theorem failed_exchange (p : Online ram x f h input output bs rs es s y k)
    (ok : Batch.Valid h s b)
    (bad : Walk status i (Traffic.exchange h.nonce (play s b).entries) j false xs) :
    ∃ m op tail pre e post v,
      Traffic.exchange h.nonce (play s b).entries = xs ++ op::tail ∧
      Walk status i xs m true xs ∧ Traffic.Poll status m op j false ∧
      Cause status op.transmit m j ∧ Interrupted ram x f h es s y k b xs op pre e post v := by
  obtain ⟨m,op,tail,eq,moved,fail⟩ := bad.failed
  obtain ⟨pre,e,post,here,rest,atEntry,before,one,_⟩ := segment eq
  obtain ⟨lt,dir,fixed,part⟩ := offsets one
  obtain ⟨ord,off⟩ := ordinal (nonce := h.nonce) (pre := pre) lt
  obtain ⟨v,a⟩ := published p ok atEntry
  refine ⟨m,op,tail,pre,e,post,v,eq,moved,fail,(cause fixed).mp fail,atEntry,a,
    by rw [before,ord],by rw [before,off,dir],?_,site.2,?_,p.close.run.measure.append a.meter,
    ?_,a.selector.trans (zero ok),a.shutdown ok (.refl v),fun _ l => a.shutdown ok l⟩
  · rw [before,off,dir]; exact ports _ lt
  · rcases part with ⟨seen,x,left,out,hx,rfl,_⟩ | ⟨seen,x,left,ack,hx,rfl,_⟩
    · exact .inl ⟨seen,x,left,a.record.trans out,by rw [before,hx],rfl⟩
    · obtain ⟨wire,run⟩ := capture ok atEntry ack
      refine .inr ⟨seen,x,left,a.ticket.trans ack,rfl,wire,?_⟩
      simp only [run,Traffic.toAck,before,hx,List.append_assoc]
  · rw [p.close.price_exact.1,← billed_total es]
    simp only [List.map_append,List.sum_append]

#print axioms failed_exchange
end FormLang.Architecture.ServiceResident.Abort
