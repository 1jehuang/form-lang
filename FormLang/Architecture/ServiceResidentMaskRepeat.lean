import FormLang.Architecture.ServiceResidentMaskPark
import FormLang.Architecture.ServiceResidentMaskPath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Traffic (Quiet)

variable {s : S} {st d : Status} {f : Supply} {x : XSt} {n : Nat}

/-- A genuine first-mask entry. No fresh stack, controller or UART state. -/
structure Start (x : XSt) (s : S) : Prop extends Waiting x s s where
  pc : s.pc = 0x11e428

theorem initial {ram cpu plan x ie st d q s rs h} (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie st d q = some (.header s,rs))
    (a : Enroll.Installed ram x h s) : Start x s :=
  ⟨⟨held boot r a,rfl,rfl,a.ports.2.2.2⟩,a.pc⟩

theorem quietCost (n : Nat) : lowCost (n+1) = lowCost n + (idleSteps n+1+1) := by
  cases n <;> simp [lowCost,idleSteps] <;> omega

/-- The first miss goes through the initial phase branch. Every later miss
returns to the low loop, paying one actual interrupt excursion per miss. -/
theorem Start.wait (a : Start x s) (q : Quiet st false s.reads n) (supply : Enough f s.reads n)
    (d : Status) : ∃ t, Path st d f (lowCost n) s t ∧ Waiting x s t ∧
      t.pc = lowPC n ∧ t.reads = s.reads+n := by
  induction n with
  | zero => exact ⟨s,.cpu (n := 0) rfl,a.toWaiting,a.pc,rfl⟩
  | succ n ih =>
    obtain ⟨t,p,h,pc,k⟩ := ih (fun j l => q j (by omega)) (fun j l => supply j (by omega))
    have m : miss st t.reads := k.symm ▸ (show miss st (s.reads+n) from q n (by omega))
    have en : Offered f t.reads := k.symm ▸ supply n (by omega)
    obtain ⟨v,r,b,back,reads⟩ := h.cycle pc m d en
    rw [quietCost]
    exact ⟨v,p.join r,b,by simpa [lowPC] using back,by omega⟩

/-- If the timer can no longer resume this clean miss, the guest made
its CALL, advanced exactly one LSR cursor and did not read the UART. -/
theorem Start.park (a : Start x s) (q : Quiet st false s.reads (n+1))
    (supply : Enough f s.reads n) (d : Status) :
    ∃ t, Path st d f (lowCost n+(idleSteps n+1)) s t ∧ Parked t ∧
      t.reads = s.reads+n+1 ∧ t.rx = s.rx ∧ t.r15 = s.r15 := by
  obtain ⟨t,p,h,pc,k⟩ := a.wait (fun j l => q j (by omega)) supply d
  have m : miss st t.reads := k.symm ▸ (show miss st (s.reads+n) from q n (by omega))
  obtain ⟨v,r,b,cursor,rx,mask,_⟩ := h.park pc m d f
  exact ⟨v,p.join r,b,by omega,rx,mask⟩

#print axioms initial
#print axioms quietCost
#print axioms Start.wait
#print axioms Start.park

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
