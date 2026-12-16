import FormLang.Architecture.ServiceResidentHello
import FormLang.Architecture.ServiceResidentNonceTimeline
import FormLang.Architecture.ServiceResidentNonceBound
import FormLang.Architecture.ServiceResidentNonceReceipt
import FormLang.Architecture.ServiceResidentNonceHandoff
import FormLang.Architecture.ServiceResidentNonceLedger

/-! Receipts distinguish the planned word from the actual byte prefix. An
interrupted word is never interpreted as a successful header. Counts begin
at the controller CALL and include the terminal wipe on both refusal exits. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResident.Raw Sys.KResident
open ServicePilotWirePoll (Status)

structure Refusal (x : XSt) (p : Prime.S) (v : S) (n c : Nat) : Prop where
  frame : v.base.m.mem = (rejectedHeader x n (7+c)).m.mem
  caller : ServiceResident.Callee x (returned x p v)
  scrub : ServiceResidentBus.Certified (returned x p v) 0x1003da false 20523

/-- A receipt starting with the whole greeting, including rejected and
stalled continuations. No suffix is consumed on either nonce failure. -/
structure Report (x : XSt) (p : Prime.S) (st d : Status) (j : Nat) (xs : List Traffic.Op)
    (tag : Tag) (i k n : Nat) (ok : Bool) (ys : List Traffic.Op) (u : Hello.S) (v : S) : Prop where
  greeting : Hello.Evidence x p st i true (Traffic.send Hello.bytes) u
  fit : n < 2^64
  walk : Traffic.Walk st i (Traffic.receive (putLE 8 n)) k ok ys
  samples : i ≤ k ∧ k ≤ i+8000000 ∧ k ≤ j
  read : Result (Prime.arrive x p) u st d i k ok ys.length n v
  word : ok = true → v.base.m.mem 0x11b408 = n
  onward : ok = true → n ≠ 0 → (∃ zs, xs = Traffic.send Hello.bytes ++ ys ++ zs) ∧
    1632 ≤ price st i k ok ys.length n ∧ price st i k ok ys.length n ≤ 120001512
  reject : ok = false ∨ n = 0 → j = k ∧ xs = Traffic.send Hello.bytes ++ ys ∧ tag = .rejected ∧
    22050 ≤ price st i k ok ys.length n ∧ price st i k ok ys.length n ≤ 120022037 ∧
    Refusal x p v n ys.length
  all : ∀ ie, Timeline x ie st d (price st i k ok ys.length n) (terminal x p v)

variable {ram cpu plan x p f st d limit j xs tag i u}

theorem report (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (r : Receipt ram x f st d limit j xs tag)
    (g : Hello.Evidence x p st i true (Traffic.send Hello.bytes) u) :
    ∃ k n ok ys v, Report x p st d j xs tag i k n ok ys u v := by
  obtain ⟨n,k,ok,ys,fit,path,le,src,eq⟩ := receipt r g.walk
  have live : Text (Prime.arrive x p).m.mem := attached boot set
  obtain ⟨v,a⟩ := execute live g.endAt fit path src
  have reject (bad : ok = false ∨ n = 0) : Refusal x p v n ys.length := by
    obtain ⟨_,sp,ax⟩ := a.back bad
    have size := a.size
    have len : ys.length ≤ 8 := by split at size <;> omega
    have back : ys.length < 8 ∨ n = 0 := by
      rcases bad with rfl | z
      · exact .inl size
      · exact .inr z
    have short : ((putLE 8 n).take ys.length).length ≤ 8 := by rw [List.length_take,putLE_length]; exact Nat.min_le_right _ _
    obtain ⟨caller,map⟩ := shutdown boot set short a.base sp ax
    exact ⟨by rw [a.base,rejected_mem set n _ len back],caller,map⟩
  obtain ⟨lo,hi,good,zero,short⟩ := bound path
  obtain ⟨_,txmin,txmax⟩ := g.online rfl
  refine ⟨k,n,ok,ys,v,g,fit,path,⟨lo,hi,le⟩,a,live_word boot set a,?_,?_,
    fun ie => a.timeline g set ie fun bad => (reject bad).scrub⟩
  · intro full nz
    obtain ⟨low,high⟩ := good full nz
    rcases eq with h | ⟨h,_⟩
    · refine ⟨h.2.2,?_⟩
      rw [price,ite_eq_left (And.intro full nz)]
      omega
    · exact False.elim (nz (h.resolve_left (by simp [full])))
  · intro bad
    have failed : ¬ (ok = true ∧ n ≠ 0) := by rintro ⟨live,nz⟩; exact nz (bad.resolve_left (by simp [live]))
    rcases eq with ⟨yes,nz,_⟩ | ⟨_,endAt,ys',tag'⟩
    · exact (failed ⟨yes,nz⟩).elim
    have range : 10 ≤ cost st i k ok ys.length n ∧ cost st i k ok ys.length n ≤ 64000053 := by
      cases ok
      · have b := short rfl; omega
      · have b := zero rfl (bad.resolve_left (by decide)); omega
    refine ⟨endAt,ys',tag',?_,?_,reject bad⟩ <;> rw [price,ite_eq_right failed] <;> omega

#print axioms report
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
