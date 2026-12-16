import FormLang.Architecture.ServiceResidentEnrollDelayed

/-! One fixed-form controller entry, including the linked instructions
through the READY echo. On STOP we carry the resulting machine, not a
new Controller.start, through the projected loop and terminal path.
The remaining loop effects do not assert C reachability, hardware
fidelity, physical I/O, authenticated origin or durable settlement. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

structure Enrolled (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) : Prop where
  header : Enroll.Linked mem x st d j ops tag
  finish : tag = .stopped → ops = Traffic.schedule h bs ∧ ∃ v rs y k,
    Enroll.Started mem x st d h v ∧ v.reads ≤ j ∧
    Traffic.Walk st v.reads (Traffic.rounds h h.start bs) j true (Traffic.rounds h h.start bs) ∧
    Enroll.Complete mem x f h bs t u n st j v rs y k

/-- A projection of the same receipt and approved book. The tag describes
the whole receipt, so a rejection need not be a header failure. -/
theorem enrolled {mem cpu plan x f st tail limit j ops tag h m xs u n bs t}
    (boot : Startup.Run mem cpu plan x) (verified : Verified h m xs u n bs t)
    (r : Raw.Receipt mem x f st (offered t.input tail) limit j ops tag)
    (obs : Observed mem x f st j ops tag h bs t m n) :
    Enrolled mem x f st (offered t.input tail) j ops tag h bs t u n := by
  have set := Prime.setup boot
  have a := Enroll.linked boot set r (Nonce.linked boot set r)
  refine ⟨a,?_⟩
  rintro rfl
  exact Enroll.completed verified r obs a

/-- One boot is chosen before either tape. Every input has a projected
receipt for every representable turn horizon. A successful private check
additionally gives a complete first-ready witness on any suffix, even
when the chosen observation horizon would not extend to STOP. -/
theorem execute_enrolled (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ CheckedStream mem x ∧ Nonce.Shared.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Enroll.Linked mem x st d j ops tag) ∧
      ∀ {hdr initial h m xs u n}, start? hdr initial = some (h,m) → Approved h h.start m xs u n →
        ∃ bs t, Verified h m xs u n bs t ∧ ∀ f tail,
          (∀ st limit, 16*limit < 2^64 → ∃ j ops tag,
            Raw.Receipt mem x f st (offered t.input tail) limit j ops tag ∧
            Raw.Samples st limit j ops tag ∧ Observed mem x f st j ops tag h bs t m n ∧
            Enrolled mem x f st (offered t.input tail) j ops tag h bs t u n) ∧
          (let d := offered t.input tail
           let j := t.input.length + t.output.length
           Raw.Receipt mem x f (fun _ => 0x21) d (bs.length+1) j (Traffic.schedule h bs) .stopped ∧
           ∃ v rs y k, Enroll.Started mem x (fun _ => 0x21) d h v ∧ v.reads = 30 + 16*h.accounts.length ∧
             Enroll.price v.reads h = 1960 + 234*h.accounts.length ∧
             v.reads ≤ j ∧ (∃ rest, Traffic.schedule h bs = Enroll.opening h ++ rest) ∧
             Enroll.Complete mem x f h bs t u n (fun _ => 0x21) j v rs y k) := by
  obtain ⟨x,boot,stream,bus⟩ := execute_shared mem cpu plan
  have set := Prime.setup boot
  refine ⟨x,boot,stream,bus,?_,?_⟩
  · intro f st d limit fit
    obtain ⟨j,ops,tag,r⟩ := Raw.run boot.armed f st d limit fit
    exact ⟨j,ops,tag,r,Enroll.linked boot set r (Nonce.linked boot set r)⟩
  intro hdr initial h m xs u n start approved
  obtain ⟨bs,t,ver,run⟩ := stream start approved
  refine ⟨bs,t,ver,fun f tail => ⟨?_,Enroll.checked boot set ver f tail⟩⟩
  intro st limit fit
  obtain ⟨j,ops,tag,r,samples,obs,_⟩ := run f st tail limit fit
  exact ⟨j,ops,tag,r,samples,obs,enrolled boot ver r obs⟩

#print axioms enrolled
#print axioms execute_enrolled
end FormLang.Architecture.ServiceResident.Grant
