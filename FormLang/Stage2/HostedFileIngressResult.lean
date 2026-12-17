import FormLang.Stage2.HostedFileIngressRead

/-! Read back the report and the data in the same RAM. A successful
zero-length transfer and an error both return length zero, but only the
former sets the pass bit. ENOENT is tested at the initial stat only. -/
namespace FormLang.Stage2.HostedFile.Ingress
open Artifact (Bytes codes)
open ProofInbox (Path ReadCall observations Directory)
open ProofInbox.Metadata (Inputs)
open HostPath (cells)

structure Result (e : Inputs) (world : Directory) (q : Path) (d m : Nat) (b : Mem) : Prop where
  pass : b 50005 = if (out e q d m).isSome then 1 else 0
  actual : b 50006 = ((out e q d m).getD []).length
  diagnostic : b 50007 = 0 ↔ b 50005 = 1
  missing : b 50008 = if (e.packet q).input.path.reply.x.r 0 = Stat.enoent then 1 else 0
  absent : b 50008 = 1 → b 50005 = 0 ∧ b 50006 = 0 ∧ b 50007 = 4
  data : ∀ ⦃src⦄, out e q d m = some src → cells b d src.length = src ∧
    src = codes (e.packet q).body ∧ world q = some (e.packet q).body

variable {seed : Bytes} {e : Inputs} {world : Directory} {q : Path} {g : ProofGate.Ingress.Page}
  {d m : Nat} {a b : Mem} {o : ReadReplies} {wr : WriteReplies} {t : St} {es : List HostPort.Event}

theorem Packets.result (p : Packets (e.packet q) m o) (call : ReadCall (observations e.env) e.path q d m)
    (h : e.Honest world) (r : Request g e q d m a) (post : Post a o wr t es) :
    Result e world q d m t.mem := by
  have eq := p.refines call h r post
  change (if t.mem 50005 = 1 then some (cells t.mem (a 50002) (t.mem 50006 / a 50004)) else none) =
    out e q d m at eq
  rw [r.data,r.width,Nat.div_one] at eq
  obtain ⟨_,u,_,_,_,_,_,_,_,cut⟩ := post.readCut _ r.accepted r.reading
  refine ⟨?_,?_,?_,?_,cut.absent,?_⟩
  · rw [← eq,cut.pass]; cases Read.ok u o <;> rfl
  · rw [← eq]
    split
    · exact (cells_length ..).symm
    · rename_i fail
      rw [cut.actual,ite_eq_right (fun ok => fail (cut.pass_iff.mpr ok))]; rfl
  · rw [cut.error,Read.error_iff,cut.pass_iff]
  · rw [cut.missing,p.entry.rc]
  · intro src got
    have actual := eq.trans got
    split at actual <;> try contradiction
    have transferred := Option.some.inj actual
    obtain ⟨sel,_,bytes⟩ := out_some got
    refine ⟨?_,bytes,(h.stable q sel.1).1⟩
    rw [← transferred,cells_length]

theorem post (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world)
    (packed : ProofGate.Ingress.Packed seed e q d m g) (fits : Fits (e.packet q) m)
    (run : Post (raw g e q d m) (canonical (e.packet q)) wr t es) : Result e world q d m t.mem :=
  (fits.packets call h).result call h (request call packed) run

namespace Result
variable (r : Result e world q d m b)
include r

theorem pass_iff : b 50005 = 1 ↔ (out e q d m).isSome = true := by
  rw [r.pass]; cases out e q d m <;> simp

theorem missing_iff : b 50008 = 1 ↔ (e.packet q).input.path.reply.x.r 0 = Stat.enoent := by
  rw [r.missing]; split <;> simp_all

theorem received : (if b 50005 = 1 then some (cells b d (b 50006)) else none) = out e q d m := by
  rw [r.pass,r.actual]
  cases got : out e q d m with
  | none => rfl
  | some src => exact congrArg some (r.data got).1

/-- On success the complete returned RAM range repacks to the mounted
byte string, not just a prefix or a NUL-terminated approximation. -/
theorem success (ok : b 50005 = 1) : b 50006 = (e.packet q).body.length ∧
    cells b d (b 50006) = codes (e.packet q).body ∧
    HostPacking.pack 1 (cells b d (b 50006)) = some (e.packet q).body ∧
    world q = some (e.packet q).body := by
  have got := r.received
  rw [ite_eq_left ok] at got
  obtain ⟨_,bytes,entry⟩ := r.data got.symm
  refine ⟨?_,bytes,by rw [bytes,HostPath.pack_codes],entry⟩
  have len := congrArg List.length bytes
  simpa only [cells_length,codes,List.length_map] using len

/-- The raw count and close register, not a successful OS transcript,
determine the result after the entry and descriptor guards. -/
theorem ready_iff (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world) :
    b 50005 = 1 ↔ (e.packet q).ready ∧ (e.packet q).input.path.raw.size ≤ m := by
  rw [r.pass_iff]
  by_cases sel : (e.packet q).passed ∧ (e.packet q).input.path.raw.size ≤ m
  · have opened : e.env q = some ((e.packet q).port (e.follow q)) := by
      rw [Inputs.env,ite_eq_left sel.1]
    obtain ⟨_,_,ran,_⟩ := h.read.command call opened sel.2
    rw [out,observations,opened,Option.bind_some,← ran.refines,ran.exact,← Inputs.available_iff]
    refine ⟨fun ok => ⟨⟨_,opened,ok⟩,sel.2⟩,?_⟩
    rintro ⟨⟨_,same,ok⟩,_⟩
    cases Option.some.inj (opened.symm.trans same)
    exact ok
  refine iff_of_false (fun hit => ?_) (fun ok => sel ⟨ok.1.1,ok.2⟩)
  obtain ⟨_,got⟩ := Option.isSome_iff_exists.mp hit
  exact sel (out_some got).1

/-- Match even a nonempty payload that later fails the NUL check. The
measured command-6 RAM in `InputPayload` equals this returned slot range.
Only this extra command witness needs the separate mapping contract. -/
theorem measured (call : ReadCall (observations e.env) e.path q d m)
    (verified : LinuxSeed.verify seed = true) (h : e.Honest world)
    (maps : ProofInbox.ReadEnv.Mappings e.env e.path) (ok : b 50005 = 1) (nz : b 50006 ≠ 0) :
    ProofGate.InputPayload seed e world q d m (cells b d (b 50006)) := by
  obtain ⟨ready,within⟩ := (r.ready_iff call h).mp ok
  obtain ⟨len,bytes,_⟩ := r.success ok
  have opened : e.env q = some ((e.packet q).port (e.follow q)) := by
    rw [Inputs.env,ite_eq_left ready.1]
  rw [bytes]
  exact ProofGate.InputPayload.reached (Inputs.unpack_exact verified h maps)
    ⟨call,opened,within,ready.2.2.1,ready.2.2.2,fun zero =>
      nz (len.trans ((h.read.opened opened).2.stable.trans zero))⟩

theorem source : ProofInbox.source (observations e.env) q d m =
    if b 50005 = 1 then
      if b 50006 = 0 ∨ 0 ∈ cells b d (b 50006) then none else some (cells b d (b 50006))
    else none := by
  simp only [ProofInbox.source,Option.bind_eq_bind]
  rw [← Option.bind_assoc]
  have got := r.received
  unfold out at got
  rw [← got]
  split
  · simp only [Option.bind_some,← List.length_eq_zero_iff,cells_length]
  · rfl

/-- A failed slot read, an empty file or a NUL in the returned cells
prevents the *whole* closure. No claim that later calls were issued. -/
theorem reject (call : ReadCall (observations e.env) e.path q d m)
    (bad : b 50005 ≠ 1 ∨ b 50006 = 0 ∨ 0 ∈ cells b d (b 50006)) :
    ProofInbox.load (observations e.env) e.path = none := by
  have failed : ProofInbox.source (observations e.env) q d m = none := by
    rw [r.source]
    split
    · rename_i ok; exact ite_eq_left (bad.resolve_left (fun no => no ok))
    · rfl
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro files loaded
  obtain ⟨_,_,first,_⟩ := ProofInbox.load_iff.mp loaded
  obtain ⟨_,_,_,pos,rfl,site⟩ := (ReadCall.iff_position loaded first.valid).mp call
  obtain ⟨_,seen,size⟩ := ProofInbox.read_position loaded first.valid pos
  rw [← site] at size
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  cases failed.symm.trans ((ProofInbox.source_iff lo hi room cap).mpr ⟨seen,size⟩)

end Result
end FormLang.Stage2.HostedFile.Ingress
