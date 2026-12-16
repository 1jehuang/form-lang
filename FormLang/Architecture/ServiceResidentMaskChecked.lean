import FormLang.Architecture.ServiceResidentMaskWire
import FormLang.Architecture.ServiceResidentMaskResume
import FormLang.Architecture.ServiceResidentMaskContract
import FormLang.Architecture.ServiceResidentMaskPolls

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResident.Grant
open Sys.KResident.Review (Book)

/-- A continuation from a *particular* actual machine. The rest of
scheduling and charged execution is the existing loop projection. The
walk starts after both polls, not at the beginning of the header. -/
structure Continued (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (bs : List Batch) (tr : Stream.Trace)
    (u : State) (book : Book) (s : S) (lo hi : Nat) (f : Supply) (t : S) : Prop where
  run : Clock st d f s (acceptedCost (lo-s.reads) (hi-lo)) t
  selected : Selected d s t
  cursor : t.reads = hi
  branch : t.pc = (if bs.isEmpty then 0x11e989 else 0x11e4c0)
  chosen : (machine t).r 13 = requested bs
  suffix : Traffic.Walk st t.reads (remainder h bs) j true (remainder h bs)
  complete : ∃ rs y k, Enroll.Complete ram x inputs h bs tr u book st j t rs y k

/-- The approved schedule does not supply IRQ0. Even after a stopped
projected receipt the first mask may stall. Make the condition exact. -/
structure Checked (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (bs : List Batch) (tr : Stream.Trace)
    (u : State) (book : Book) (s : S) (lo hi : Nat) : Prop where
  live : Entry ram x h s
  mask : pair d s = requested bs
  seen : Seen st d s lo hi
  range : s.reads < lo ∧ lo < hi ∧ hi ≤ j ∧ hi-lo ≤ 1000000
  cost : 36 ≤ acceptedCost (lo-s.reads) (hi-lo) ∧
    (acceptedCost (lo-s.reads) (hi-lo) = 36 ↔ lo = s.reads+1 ∧ hi = lo+1) ∧
    acceptedCost (lo-s.reads) (hi-lo) ≤ 8*(hi-s.reads)+27
  enough : ∀ f : Supply, Enough f s.reads (lo-s.reads-1) →
    ∃ t, Continued ram x inputs st d j h bs tr u book s lo hi f t
  missing : ∀ f : Supply, ¬ Enough f s.reads (lo-s.reads-1) → ∃ n t, Stuck st d f s n t

theorem checked {ram x h s m xs u book bs tr st tail j lo hi}
    (a : Entry ram x h s) (v : Verified h m xs u book bs tr) (inputs : Controller.Inputs)
    (rx : s.rx = h.bytes.length)
    (all : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs))
    (l : Traffic.Poll st s.reads (.idle (offered tr.input tail s.rx)) lo true)
    (r : Traffic.Poll st lo (.rx (offered tr.input tail (s.rx+1))) hi true) (le : hi ≤ j)
    (suffix : Traffic.Walk st hi (remainder h bs) j true (remainder h bs)) :
    Checked ram x inputs st (offered tr.input tail) j h bs tr u book s lo hi := by
  let d := offered tr.input tail
  obtain ⟨eq,ok,stop⟩ := wire v.run tail rx
  have seen : Seen st d s lo hi := ⟨l,r,by rw [show pair d s = _ from eq,a.installed.mask,ok]⟩
  obtain ⟨i,li,q,_⟩ := low_ok l
  obtain ⟨k,lt,num,_,_⟩ := Nonce.success r
  obtain ⟨lower,fast,upper,_⟩ := charge (lo := lo-s.reads) (hi := hi-lo) (by omega) (by omega) (by omega)
  refine ⟨a,eq,seen,⟨by omega,by omega,le,by omega⟩,⟨lower,?_,by omega⟩,?_,?_⟩
  · rw [fast]; omega
  · intro f en
    obtain ⟨_,_,_,t,c,selected,reads⟩ := a.start.accept seen en
    refine ⟨t,c,selected,reads,?_,selected.r13.trans eq,?_,selected.complete a.installed c.path v inputs all⟩
    · rw [selected.pc,acceptPC,show pair d s = _ from eq]
      by_cases empty : bs = []
      · rw [ite_eq_left (stop.mpr empty),empty]; rfl
      · rw [ite_eq_right (mt stop.mp empty)]; simp [empty]
    · rw [reads]; exact suffix
  · intro f no
    have cnt : lo-s.reads-1 = i := by omega
    rw [cnt] at no
    exact a.start.starved q no d

#print axioms checked

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
