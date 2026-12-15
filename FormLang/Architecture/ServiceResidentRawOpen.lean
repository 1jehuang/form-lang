import FormLang.Architecture.ServiceResidentRawIndex
import FormLang.Architecture.ServiceResidentRawHeader
import FormLang.Architecture.ServiceResidentRawEarly
import FormLang.Architecture.ServiceResidentPollCursor

/-! Startup on raw RX and LSR streams. The framing window is not a transfer.
Only bytes preceding the first failed poll or through a rejected field move. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ResidentPoll (Cursor HeaderMeter)

def short (n : Nat) : Bytes := if n = 0 then putLE 8 0 else putLE 8 n ++ putLE 2 0

def greet (n : Nat) := Traffic.send "FORM16\n".toUTF8.toList ++ Traffic.receive (short n)

theorem noHeader {n : Nat} (fit : n < 2^64) (rest : Bytes) :
    readHeader (short n ++ rest) = none := by
  unfold short readHeader
  split
  · simp only [getLE_putLE 8 0 rest (by decide)]
    cases getLE 2 rest <;> simp
  · simp [List.append_assoc,getLE_putLE 8 _ _ fit,getLE_putLE 2 0 rest (by decide)]

/-- A true poll result here means the last byte of an invalid field arrived. -/
inductive Head (x : XSt) (status : Status) (j : Nat) (xs : List Op) : Prop where
  | malformed {n : Nat} {pass : Bool} (fit : n < 2^64)
      (run : Walk status 0 (greet n) j pass xs) (full : pass = true → xs = greet n)
      (bound : j ≤ 17*1000000)
      (frame : Abort.Early.Frame x (rejectedHeader x n xs.length))
      (result : Abort.Rejected x (Abort.Early.returned (rejectedHeader x n xs.length)))
  | interrupted {h : Header} (ok : h.Valid) (m : HeaderMeter status h j false xs)
      (failure : Abort.Early.Failed x h xs)

private theorem short_walk {n : Nat} (armed : Startup.Armed ram x) (fit : n < 2^64)
    (eq : window d 0 266 = short n ++ raw) (status : Status) :
    ∃ j xs, Follows d 0 xs ∧ Head x status j xs := by
  have agree : Follows d 0 (greet n) := by
    apply follows (n := 266) (tail := raw)
    simpa only [greet, Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream,
      Bool.false_eq_true, ↓reduceIte, List.nil_append] using eq
  have fixed : Traffic.idles (greet n) = 0 := by
    rw [greet, Traffic.idles_append, Traffic.send_fixed, Traffic.receive_fixed]
  obtain ⟨j,pass,xs,run,_,hi,full⟩ := Abort.finite status 0 (greet n) fixed
  have size : (greet n).length ≤ 17 := by
    have seven : "FORM16\n".toUTF8.toList.length = 7 := by decide +kernel
    unfold greet short
    split <;> simp only [Traffic.send,Traffic.receive,List.length_map,List.length_append,
      putLE_length,seven] <;> decide
  obtain ⟨fr,reject⟩ := early armed n xs.length
  refine ⟨j,xs,agree.walk run,.malformed fit run full ?_ fr reject⟩
  rw [Nat.zero_add] at hi
  apply Nat.le_trans hi
  apply Nat.mul_le_mul_right
  cases pass
  · obtain ⟨_,_,_,cut,_⟩ := run.failed
    rw [cut,List.length_append,List.length_cons] at size
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simpa only [full rfl, ↓reduceIte, Nat.add_zero] using size

theorem opening (armed : Startup.Armed ram x) (f : Controller.Inputs)
    (status : Status) (d : Nat → UInt8) :
    (∃ j xs, Follows d 0 xs ∧ Head x status j xs) ∨
    ∃ h j, Follows d 0 (Traffic.startup h) ∧
      Cursor ram x f h status [] [] h.start (Controller.start x h) 0 j (Traffic.startup h) := by
  rcases header (raw := window d 0 266) (by simp [window_length]) with
    ⟨tail,eq⟩ | ⟨n,tail,nz,fit,eq⟩ | ⟨h,tail,parse⟩
  · exact .inl (short_walk (n := 0) armed (by decide) eq status)
  · exact .inl (short_walk (raw := tail) armed fit (by simpa only [short, ite_eq_right nz] using eq) status)
  obtain ⟨ok,eq⟩ := readHeader_iff.mp parse
  have agree : Follows d 0 (Traffic.startup h) := by
    apply follows (n := 266) (tail := tail)
    simpa only [Traffic.startup, Traffic.stream_append, Traffic.send_stream,
      Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil] using eq
  obtain ⟨j,pass,xs,m⟩ := ResidentPoll.header ok status
  cases pass
  · exact .inl ⟨j,xs,agree.walk m.run,.interrupted ok m (Abort.Early.failed armed ok m.run)⟩
  · obtain rfl := m.full rfl
    exact .inr ⟨h,j,agree,ResidentPoll.begin_at armed ok f m⟩

#print axioms header
#print axioms noHeader
#print axioms opening
end FormLang.Architecture.ServiceResident.Raw
