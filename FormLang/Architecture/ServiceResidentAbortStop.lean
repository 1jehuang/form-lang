import FormLang.Architecture.ServiceResidentAbort
import FormLang.Architecture.ServiceResidentAbortMarker
import FormLang.Architecture.ServiceResidentAbortBudget

namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)
open Return (sample afterRet)
open ServiceResidentWipe (wipe observe memory route)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es : List Entry}
  {st : State} {k i j : Nat} {status : Status} {xs : List Traffic.Op}

def drain (st : State) := [Traffic.Op.idle 0, .rx 0] ++ Traffic.send (Sys.KResident.done st.count)

theorem stop_seed (h : Header) : seed h.enabled 0 = 0 := by simp [seed]

/-- Intake failure clears ECX directly. DONE failure retains the zero-mask seed. -/
theorem refused_stop (p : Online ram x f h input output bs rs es st y k)
    (bad : Traffic.Walk status i (drain st) j false xs) :
    Shutdown x y y (y.set 1 0) ∧ (xs.length < 2 ∨ Marked true (xs.length-2)) ∧
    StopSite ∧ IntakeSites (Traffic.read resident) ∧ xs.length < 14 := by
  obtain ⟨_, op, tail, eq, _⟩ := bad.failed
  have len : (drain st).length = 14 := by simp [drain, Traffic.send, Stream.done_length]
  rw [eq, List.length_append, List.length_cons] at len
  have lt : xs.length < 14 := by omega
  have run := p.close
  have saved := run.saved
  refine ⟨shutdown_of_post saved ?_ rfl run.run.terminal.after, ?_, stop_site, intake_sites, lt⟩
  · by_cases early : xs.length < 2
    · exact Return.failed run.run.live.sp saved.ra
    · rw [← stop_seed h]
      refine Return.common run.run.live.sp saved.ra rfl rfl ?_
      simp [stop_seed]
  · by_cases early : xs.length < 2
    · exact .inl early
    · exact .inr (marker true _ (by omega))

structure Stopped (x y : XSt) (st : State) (status : Status) (i j : Nat) : Prop where
  pos : 0 < j
  final : ∃ pre l, drain st = pre ++ [.tx (bytes y 0x11b407)] ∧
    Traffic.Walk status i pre l true pre ∧ Traffic.Poll status l (.tx (bytes y 0x11b407)) j true
  out : Return.tail (sample y (status (j-1))) =
    some (some (0x3f8,(bytes y 0x11b407).toNat),returnState y (status (j-1)))
  ret : Return.Post (sample y (status (j-1))) (returnState y (status (j-1))) true
  restored : Callee x (afterRet (returnState y (status (j-1))))
  complete : let w := afterRet (returnState y (status (j-1)))
    observe resident (route resident (UInt32.ofNat (w.r 0))) (memory (wipe resident (bytes w))) = some 0x10
  ready : ServiceResidentPages.Ready resident (wipe resident (bytes (afterRet (returnState y (status (j-1))))))

private theorem last_tx {s i j b} (pre : List Traffic.Op)
    (ok : Traffic.Walk s i (pre ++ [.tx b]) j true (pre ++ [.tx b])) :
    0 < j ∧ Traffic.Ready s true (j-1) ∧ ∃ k, Traffic.Walk s i pre k true pre ∧
      Traffic.Poll s k (.tx b) j true := by
  induction pre generalizing i with
  | nil =>
    obtain ⟨_, env⟩ := Traffic.success_iff.mp ok
    cases env with
    | cons lt miss hit rest =>
      cases rest
      exact ⟨Nat.zero_lt_succ _, hit, i, .done _, Traffic.ready miss hit (fun _ => lt)⟩
  | cons op ops ih =>
    cases ok with
    | move good rest =>
      obtain ⟨pos, hit, l, walk, poll⟩ := ih rest
      exact ⟨pos, hit, l, .move good walk, poll⟩

private theorem split_drain (seq : y.m.mem 0x11b400 = st.count) :
    ∃ pre, drain st = pre ++ [.tx (bytes y 0x11b407)] := by
  have pack : putLE 8 st.count = putLE 7 st.count ++ [UInt8.ofNat (st.count / 256^7)] := by
    simp only [putLE, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul]
    <;> rfl
  have byte : bytes y 0x11b407 = UInt8.ofNat (st.count / 256^7) := by
    change UInt8.ofNat (y.m.mem 0x11b400 / 256^7 % 256) = _
    rw [seq]
    apply UInt8.toNat_inj.mp
    simp
  refine ⟨[.idle 0, .rx 0] ++ Traffic.send ("DONE".toUTF8.toList ++ putLE 7 st.count), ?_⟩
  simp [drain, Sys.KResident.done, pack, Traffic.send, byte]

/-- The final OUT and RET are projections at the actual last hit of this drain. -/
theorem stopped (p : Online ram x f h input output bs rs es st y k)
    (ok : Traffic.Walk status i (drain st) j true (drain st)) : Stopped x y st status i j := by
  have run := p.close
  obtain ⟨pre, eq⟩ := split_drain run.run.live.seq
  rw [eq] at ok
  obtain ⟨pos, hit, l, path, poll⟩ := last_tx pre ok
  have ready : Return.Ready (sample y (status (j-1))) := by
    change status (j-1) &&& 0x1e = 0 ∧ status (j-1) &&& 0x20 ≠ 0 at hit
    rw [← UInt8.toNat_inj, Ne, ← UInt8.toNat_inj] at hit
    simpa [Return.Ready, sample, UInt8.toNat_and] using hit
  have saved : Prologue.Saved x (sample y (status (j-1))) := run.saved.transport (fun _ _ _ => rfl)
  obtain ⟨out,ret⟩ := Return.done (x := sample y (status (j-1))) run.run.live.sp saved.ra ready
  refine ⟨pos,⟨pre,l,eq,path,poll⟩,out,ret,Callee.reload saved ret,ret.success.mpr rfl,?_⟩
  rw [returnState,ret.same]; exact run.run.terminal.after

#print axioms stop_seed
#print axioms refused_stop
#print axioms stopped
end FormLang.Architecture.ServiceResident.Abort
