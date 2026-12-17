import FormLang.Architecture.ServiceResidentAdvanceVisit
import FormLang.Architecture.ServiceResidentAdvanceReplay
import FormLang.Architecture.ServiceResidentAdvanceStatus
import FormLang.Architecture.ServiceResidentAdvanceData

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

/-- The valid history is only a device for recovering a receipt. To identify
its exact CPU and price we replay solely the consumed parts of the two
new tapes, *without* constraining their contents before the input cursors. -/
theorem Visit.linked (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) {s}
    (h : Refusal.Exchange origin v u w a.first (Echo.cursor a) a.out k (.ack s)) :
    r.Linked k s := by
  have src := r.receipt.sent.origin
  have valid := r.receipt.sent.slot
  obtain ⟨bytes,i,l,tx,rx⟩ := (h.matches r.anchor src).mp ⟨s,rfl⟩
  rw [src.record] at tx
  have slot := amended valid tx rx
  obtain ⟨post,sent⟩ := src.send slot
  obtain ⟨m,last,p⟩ := Echo.bind sent r.receipt.live (data valid r.receipt.input bytes i l)
  have ack := Refusal.receipt p origin
  obtain ⟨new,final⟩ := ungraft (i := a.first) (r := Echo.cursor a) (out := a.out) ack
    r.armed false (fun _ => none)
  obtain ⟨old,stop⟩ := h.execute false (fun _ => none)
  have eq := (Refusal.first new final k).2.1.mp ⟨_,old,stop⟩
  rw [eq] at old
  cases Option.some.inj (old.symm.trans new)
  exact ⟨_,_,_,_,amend a i l,post,m,rfl,rfl,eq,p⟩

theorem Visit.accepted (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) {s}
    (h : Refusal.Exchange origin v u w a.first (Echo.cursor a) a.out k (.ack s)) :
    ∃ y, Cycle r u w (k+ticks c gs) (.scan s (finish gs y)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := r.linked h
  obtain ⟨y,path⟩ := proceed p r.anchor r.ticket
  exact ⟨y,.accepted h (r.linked h) path⟩

/-- Local totality starts at the indexed publication. The supplied tapes
need not agree even on the prior history; the two offsets are absolute. -/
theorem Visit.total (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) (u w : Status) :
    ∃ k b, Cycle r u w k b := by
  obtain ⟨_,_,ex⟩ := Refusal.exchange r.anchor r.receipt.sent.origin u w a.first (Echo.cursor a) a.out
  cases ex with
  | short tx recovery => exact ⟨_,_,.refused (.short tx recovery)⟩
  | refused tx rx recovery => exact ⟨_,_,.refused (.refused tx rx recovery)⟩
  | accepted tx rx =>
    obtain ⟨y,path⟩ := r.accepted (.accepted tx rx)
    exact ⟨_,_,path⟩

#print axioms Visit.linked
#print axioms Visit.accepted
#print axioms Visit.total

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
