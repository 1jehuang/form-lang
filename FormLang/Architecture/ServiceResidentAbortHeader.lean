import FormLang.Architecture.ServiceResidentAbortHeaderStack
import FormLang.Architecture.ServiceResidentAbortHeaderShape
import FormLang.Architecture.ServiceResidentAbortTurn

/-! Uniform failure observer, including early returns with a different stack
layout. The transfer count is exclusive of the byte whose poll failed.
Header.Valid constrains the offered bytes, not how many made it into RAM. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
open ServiceResidentWipe (wipe memory route observe)
open ServicePilotLiveDecode (bytes)

/-- Failure after the projected near RET, independent of which epilogue ran. -/
structure Rejected (x w : XSt) : Prop where
  caller : Callee x w
  eax : w.r 0 = 0
  terminal : ServiceResidentWipe.Post resident false (bytes w)
  refused : observe resident (route resident (UInt32.ofNat (w.r 0)))
    (memory (wipe resident (bytes w))) = some 0x11
  noSuccess : ∀ rd, observe resident (route resident (UInt32.ofNat (w.r 0))) rd ≠ some 0x10
  ready : ServiceResidentPages.Ready resident (wipe resident (bytes w))

theorem Shutdown.rejected {z w : XSt} (a : Shutdown x v z w) : Rejected x (Return.afterRet w) :=
  ⟨a.restored,a.ret.eax,ServiceResidentWipe.terminal Return.wipeCode _ _,a.refused,a.noSuccess,a.ready⟩

theorem Loss.rejected (bad : Loss ram x f h es s y k b status i j xs) : ∃ w, Rejected x w := by
  cases bad with
  | intake _ _ ret => exact ⟨_,ret.rejected⟩
  | publication _ _ _ _ _ r => exact ⟨_,r.finish.rejected⟩
  | next _ _ stop =>
    obtain ⟨_,_,_,_,_,_,_,ret⟩ := stop.endState
    exact ⟨_,ret.rejected⟩

namespace Early

/-- Startup can fail before even the first greeting byte. In particular we
use the page entries of the armed state, not an assumed Online witness. -/
structure Failed (x : XSt) (h : Header) (xs : List Op) : Prop where
  site : HeaderSite xs.length h.accounts.length
  input : Traffic.stream false xs = h.bytes.take (xs.length-7)
  output : Traffic.stream true xs = h.ready.take (xs.length - (Traffic.stream false xs).length)
  frame : Frame x (unwind (stage x h xs.length) xs.length)
  result : Rejected x (returned (unwind (stage x h xs.length) xs.length))

theorem failed (armed : Startup.Armed ram x) (ok : h.Valid)
    (bad : Walk status i (Traffic.startup h) j false xs) : Failed x h xs := by
  obtain ⟨_,op,ys,eq,_⟩ := bad.failed
  obtain ⟨_,rx,tx⟩ := header_split eq
  have len := (header_shape ok).1
  rw [eq,List.length_append,List.length_cons] at len
  have cut := frame armed ok xs.length
  refine ⟨header_site _ _ (by omega),rx,tx,cut,?_⟩
  let w := returned (unwind (stage x h xs.length) xs.length)
  have eax : w.r 0 = 0 := cut.eax
  have path : route resident (UInt32.ofNat (w.r 0)) = false := by
    rw [eax,route,ServiceResidentWipe.decoded Return.wipeCode]; rfl
  have post := ServiceResidentWipe.terminal Return.wipeCode false (bytes w)
  refine ⟨cut.caller,eax,post,?_,?_,?_⟩
  · rw [path]; exact post.status
  · rw [path]; exact ServiceResidentWipe.failure Return.wipeCode
  · rw [cut.same]
    exact ServiceResidentWipe.ready Return.wipeCode (Controller.source_ready armed.source)

end Early

#print axioms HeaderWrite.frame
#print axioms header_site
#print axioms header_shape
#print axioms header_split
#print axioms Shutdown.rejected
#print axioms Loss.rejected
#print axioms Early.failed
end FormLang.Architecture.ServiceResident.Abort
