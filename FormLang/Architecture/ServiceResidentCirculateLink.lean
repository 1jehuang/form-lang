import FormLang.Architecture.ServiceResidentCirculateChain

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
/-- An ACK supplies the whole next selector input. There is no such
input after a refused exchange. -/
structure Link where
  first : Bool
  cpu : XSt
  io : Channels
  bank : Bank

def Row.link (r : Row) : Link := ⟨r.first,r.input,r.io,r.report.before⟩

def follow (src : Option Link) (r : Row) : Option Link := do
  let _ ← src
  match r.last with
  | .ack z => some ⟨false,Echo.machine z,after z,r.report.after⟩
  | _ => none

/-- The actual terminal state is the continuation of the last ACK, or
the initial CALL if the sequence was already exhausted. On transmission
failure there is no speculative selector or unearned response. -/
def Ending (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (u w : Status)
    (n : Nat) (es : List Entry) (link : Option Link) : End → Prop
  | .next i y dst => ∃ x s c, link = some ⟨false,x,dst,s⟩ ∧
      Boundary ram origin h n s [] x ∧ Advance.Vacant x y (Sys.Kernel.rec i) (x.r 13) c
  | .full first c b => ∃ x s io e tail sel bad, link = some ⟨first,x,io,s⟩ ∧
      es = e::tail ∧ c.owner = e.frame.owner ∧ Selection first x sel c ∧
      Repeat.Overflow ram origin h.nonce s e tail sel bad ∧
      Refusal.Recovery origin bad u w io.reads io.rx io.sent b
  | .refused last => link = none ∧ Resume.Erased last

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

theorem Chain.link (p : Chain ram origin h f u w n s es first x io rows out) {i : Nat} (ix : rows[i]? = some row) :
    (rows.take i).foldl follow (some ⟨first,x,io,s⟩) = some row.link := by
  induction p generalizing i with
  | done | full => simp at ix
  | refused a _ =>
    cases i with
    | zero => simp at ix; subst row; simp [Row.link]; exact a.source.symm
    | succ => simp at ix
  | more a _ ih =>
    cases i with
    | zero => simp at ix; subst row; simp [Row.link]; exact a.source.symm
    | succ i => exact ih (i := i) ix

theorem Chain.ending (p : Chain ram origin h f u w n s es first x io rows out) :
    Ending ram origin h u w (n+rows.length) (es.drop rows.length)
      (rows.foldl follow (some ⟨first,x,io,s⟩)) out := by
  induction p with
  | done b _ vacant => exact ⟨_,_,_,rfl,b,vacant⟩
  | full _ selection owner ov recov => exact ⟨_,_,_,_,_,_,_,rfl,rfl,owner,selection,ov,recov⟩
  | refused a erased =>
    refine ⟨?_,erased⟩
    obtain ⟨_,_,rfl,_⟩ := erased
    rfl
  | @more n _ _ _ _ _ _ _ _ _ _ _ rs _ _ _ ih =>
    rw [List.length_cons, List.drop_succ_cons, show n + (rs.length+1) = n+1+rs.length by omega]
    exact ih

#print axioms Chain.link
#print axioms Chain.ending

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
