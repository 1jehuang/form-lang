import FormLang.Architecture.ServiceResidentCirculateCursorIO
import FormLang.Architecture.ServiceResidentCirculateInput
import FormLang.Architecture.ServiceResidentCirculateDenied

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- Exact drain criterion, including the final status cursor. A full
sequence or the first refused transmission/ACK rules it out. No input
after the last consumed element, successful guest or IRQ is assumed. -/
theorem Chain.matches (p : Chain ram origin h f u w n s es first x io rows out) {l : Nat} :
    (∃ i y dst, out = .next i y dst ∧ dst.reads = l) ↔
      n + es.length < 2^64 ∧ ServiceResident.Raw.Follows w io.rx (Traffic.exchange h.nonce es) ∧
      Traffic.Walk u io.reads (Traffic.exchange h.nonce es) l true (Traffic.exchange h.nonce es) := by
  induction p with
  | done b _ _ =>
    constructor
    · rintro ⟨i,y,dst,eq,rfl⟩
      cases eq
      exact ⟨b.fit,ServiceResident.Raw.Follows.empty _ _,.done _⟩
    · rintro ⟨_,_,path⟩
      change Traffic.Walk _ _ [] _ true [] at path
      cases path
      exact ⟨_,_,_,rfl,rfl⟩
  | full =>
    constructor
    · rintro ⟨_,_,_,eq,_⟩; contradiction
    · rintro ⟨small,_⟩
      rw [List.length_cons] at small
      omega
  | refused a erased =>
    constructor
    · rintro ⟨_,_,_,eq,_⟩; contradiction
    · rintro ⟨_,src,path⟩
      obtain ⟨z,ack⟩ := a.accepted src path
      obtain ⟨_,_,eq,_⟩ := erased
      cases ack.symm.trans eq
  | @more n s e es first x io c y a k z rest out att _ ih =>
    obtain ⟨data,path,rx⟩ := att.walk (z := z) rfl
    change z.rx = io.rx+17 at rx
    rw [ih,divide (e := e) (nonce := h.nonce) path data, List.length_cons]
    simp only [after, rx, show n + (es.length + 1) = n + 1 + es.length by omega]

#print axioms Chain.matches

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
