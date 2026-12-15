import FormLang.Architecture.ServiceResidentPollWindow

/-! Align a completed turn prefix with the real online state and a single
line-status cursor. NEXT is required to advance this relation. A charged
but unanswered reply or a partial NEXT cannot silently become a boundary. -/
namespace FormLang.Architecture.ServiceResident.ResidentPoll
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {front : List Op}

structure Cursor (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (status : Status) (bs : List Batch) (es : List Entry) (s : State) (y : XSt)
    (k i : Nat) (front : List Op) : Prop where
  online : ∃ input output rs, Online ram x f h input output bs rs es s y k ∧
    Traffic.stream false front = h.bytes ++ input ∧ Traffic.stream true front = h.ready ++ output
  moved : Walk status 0 front i true front
  clean : Vacant ram y

theorem begin_at (armed : Startup.Armed ram x) (valid : Header.Valid h) (f : Controller.Inputs)
    (m : HeaderMeter status h i true (Traffic.startup h)) :
    Cursor ram x f h status [] [] h.start (Controller.start x h) 0 i (Traffic.startup h) := by
  have p : Online ram x f h [] [] [] [] [] h.start (Controller.start x h) 0 := .start armed valid
  have markers : "FORM16\nREADY".toUTF8.toList =
      "FORM16\n".toUTF8.toList ++ "READY".toUTF8.toList := by decide +kernel
  refine ⟨⟨[],[],[],p,?_,?_⟩,m.run,p.vacant⟩ <;>
    simp only [Traffic.startup,Traffic.stream_append,Traffic.send_stream,Traffic.receive_stream,
      Header.ready,markers,List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,↓reduceIte]

theorem Cursor.next (c : Cursor ram x f h status bs es s y k i front) (ok : Batch.Valid h s b)
    (m : Meter status i (Traffic.turn h s b) 5165 j true (Traffic.turn h s b)) :
    ∃ r z n, Controller.TurnRun ram f h s y b r z n ∧ n ≤ 16960 * b.packets.length ∧
      Cursor ram x f h status (bs ++ [b]) (es ++ (play s b).entries) (play s b).after
        z (k+n) j (front ++ Traffic.turn h s b) := by
  obtain ⟨_,_,_,p,rx,tx⟩ := c.online
  obtain ⟨r,z,n,step,next⟩ := p.extend ok
  obtain ⟨a,d,_⟩ := Traffic.turn_exact h s b
  refine ⟨r,z,n,step,(turn_price step).2,⟨_,_,_,next,?_,?_⟩,c.moved.append m.run,next.vacant⟩
  · rw [Traffic.stream_append,rx,a,List.append_assoc]; rfl
  · rw [Traffic.stream_append,tx,d,List.append_assoc]; rfl

/-- Result of a complete final zero mask and DONE on this cursor, not
an external success status or a second execution. -/
structure Complete (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (bs : List Batch) (status : Status) (j : Nat) : Prop where
  endState : ∃ input output es s rs y k i front,
    Cursor ram x f h status bs es s y k i front ∧
    Traffic.schedule h bs = front ++ Abort.drain s ∧
    Meter status i (Abort.drain s) 13 j true (Abort.drain s) ∧ Abort.Stopped x y s status i j ∧
    Execution ram x f input output h bs es s rs y k ∧
    Shutdown x y (Traffic.schedule h bs) status j ∧
    ∃ D, Traffic.Completion status 1000000 D j h bs input output

theorem Cursor.finish (c : Cursor ram x f h status bs es s y k i front)
    (eq : Traffic.schedule h bs = front ++ Abort.drain s)
    (m : Meter status i (Abort.drain s) 13 j true (Abort.drain s)) :
    Complete ram x f h bs status j := by
  obtain ⟨_,_,_,p,_⟩ := c.online
  have whole := c.moved.append m.run
  rw [← eq] at whole
  obtain ⟨d,supply⟩ := Traffic.success_iff.mp whole
  obtain ⟨paid,ret⟩ := p.close.shutdown (Nat.le_refl _) supply
  exact ⟨_,_,_,_,_,_,_,_,_,c,eq,m,Abort.stopped p m.run,p.close,ret,d,paid⟩

#print axioms begin_at
#print axioms Cursor.next
#print axioms Cursor.finish
end FormLang.Architecture.ServiceResident.ResidentPoll
