import FormLang.Architecture.ServiceResidentRaw

/-! Received bytes in the resident projection, excluding failed polls. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {es pre post : List Entry} {s : State} {k : Nat} {b : Batch} {e : Entry}
  {status : ServicePilotWirePoll.Status} {i j : Nat} {out : List Traffic.Op} {op : Traffic.Op}

theorem exchange (nonce : Nat) (es : List Entry) :
    Traffic.stream false (Traffic.exchange nonce es) = es.flatMap (Entry.ack nonce) :=
  (Traffic.exchange_exact nonce es).1

theorem «partial» (p : Abort.Interrupted ram x f h es s y k b out op pre e post v) :
    ∃ a, Traffic.stream false (Traffic.intake b ++ out) =
      b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ a) ∧
      ∀ rest, a ≠ e.ack h.nonce ++ rest := by
  rcases p.bytes with ⟨seen,_,_,_,eq,_⟩ | ⟨seen,_,_,ack,_,wire,eq⟩
  · refine ⟨[],?_,?_⟩
    · rw [eq, Traffic.stream_append, (Traffic.intake_exact b).1, Traffic.stream_append,
        exchange, Traffic.send_stream]
      rfl
    · intro rest same
      have len := congrArg List.length same
      simp [(e.length h.nonce).1] at len
      omega
  · have reads := (Abort.partial_ack (p.state.ticket.symm.trans ack)).1
    refine ⟨seen,?_,wire.miss⟩
    rw [← eq, wire.rx, reads, List.append_assoc]

theorem marker (run : Traffic.Walk status i (Traffic.advance (play s b).after.count) j false out) :
    Traffic.stream false (Traffic.intake b ++ Traffic.exchange h.nonce (play s b).entries ++ out) =
      b.bytes ++ (play s b).acks h.nonce := by
  obtain ⟨_,_,_,eq,_,_⟩ := run.failed
  have sent := Traffic.send_stream false ("NEXT".toUTF8.toList ++ putLE 8 (play s b).after.count)
  change Traffic.stream false (Traffic.advance (play s b).after.count) = [] at sent
  rw [eq, Traffic.stream_append, List.append_eq_nil_iff] at sent
  rw [Traffic.stream_append, sent.1, List.append_nil, Traffic.stream_append,
    (Traffic.intake_exact b).1, exchange]
  rfl

#print axioms exchange
#print axioms «partial»
#print axioms marker
end FormLang.Architecture.ServiceResident.Charge
