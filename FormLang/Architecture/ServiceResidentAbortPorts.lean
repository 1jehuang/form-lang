import FormLang.Architecture.ServiceResidentTraffic

/-! Receipt and ACK byte positions select checked controller offsets. This
uses the TrafficLoops entry and port assumptions, not a reachability proof. -/
namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf

/-- Counter initialization for inline loops, CALL for out-of-line reads. -/
def siteAt (n : Nat) : Nat :=
  if n < 43 then
    if n < 35 then
      if n < 8 then 0x84d else if n < 16 then 0x88b else if n < 17 then 0x8c6 else
      if n < 18 then 0x8ef else if n < 19 then 0x91f else if n < 27 then 0x965 else 0x9de
    else 0xa3b
  else if n < 51 then 0xaad else 0xad8

/-- `linked.fragments` pins the reader and both TEST EAX,EAX / JZ sequences.
`Traffic.reader_step` applies at the initial and retry gates 0xe1 and 0xfd. -/
structure ReaderPort (n : Nat) : Prop where
  index : 43 ≤ n ∧ n < 52
  linked : Traffic.Linked resident
  call : ServiceResidentImage.target resident (0x11e000 + siteAt n) = some 0x11e0c0
  count : Traffic.read resident (siteAt n - 4) 4 = if n < 51 then 8 else 1
  nonIdle : Traffic.read resident (if n < 51 then 0xaa6 else 0xacc) 2 = 0xd231
  bound : Traffic.read resident 0xeb 4 = 1000000
  fail : Traffic.rel32 (Traffic.read resident) (siteAt n + 8) = 0x77c

private theorem inlinePort (pc : Nat) (tx : Bool)
    (found : Traffic.publicationSites.any (fun p =>
      p.init == pc && p.tx == tx && p.fail == 0x77c) = true) :
    ∃ p ∈ Traffic.publicationSites, p.init = pc ∧ p.tx = tx ∧ p.fail = 0x77c ∧
      Traffic.verified (Traffic.read resident) p = true := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at found
  obtain ⟨p,mem,⟨a,b⟩,c⟩ := found
  exact ⟨p,mem,a,b,c,List.all_eq_true.mp Traffic.publication_sites p mem⟩

theorem ports (n : Nat) (lt : n < 52) :
    if n < 43 then ∃ p ∈ Traffic.publicationSites, p.init = siteAt n ∧
      p.tx = decide (n < 35) ∧ p.fail = 0x77c ∧ Traffic.verified (Traffic.read resident) p = true
    else ReaderPort n := by
  by_cases early : n < 43
  · rw [ite_eq_left early]
    apply inlinePort
    by_cases tx : n < 35 <;> simp only [siteAt, early, tx, decide_true, decide_false, ↓reduceIte]
    · repeat' first | split | decide
    · decide
  · rw [ite_eq_right early]
    have offset : siteAt n = if n < 51 then 0xaad else 0xad8 := ite_eq_right early
    have r := Traffic.routes
    refine ⟨⟨Nat.le_of_not_gt early, lt⟩, Traffic.linked, ?_, ?_, ?_, r.readerCount.1, ?_⟩
    · rw [offset]; split
      · exact Traffic.linked.ackSerial
      · exact Traffic.linked.ackOwner
    · rw [offset]; split
      · exact r.ackLength.2.1
      · exact r.ackLength.2.2
    · split
      · exact r.ackMode.1
      · exact r.ackMode.2
    · rw [offset]; split
      · exact r.ackFail.2.1
      · exact r.ackFail.2.2.2.1

#print axioms ports
end FormLang.Architecture.ServiceResident.Abort
