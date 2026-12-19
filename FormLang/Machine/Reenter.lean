import FormLang.Machine.Session

namespace FormLang.Machine.Reenter
open Proc Spine Supervisor Session

variable {i : Inputs} {f : File} {k : Kernel.Image} {m : RAM} {before : BootPages.RAM}

theorem bytes {ws : Bytes} (h : Kernel.Admitted i f k) (safe : Apart f ws)
    (code : PhysicalFetch.intact f m) :
    Guard.Keep m (update ws m) ∧ PhysicalFetch.intact f (update ws m) := by
  induction ws generalizing m with
  | nil => exact ⟨fun _ _ => rfl, code⟩
  | cons w ws ih =>
    obtain ⟨away,outside⟩ := safe w List.mem_cons_self
    have step : PhysicalFetch.intact f (store w m) := by
      intro a lo hi
      have size := (BootElf.checked h.elf).2.2.2.1
      have ne : UInt64.ofNat a ≠ w.1 := by
        intro eq
        rw [← eq, UInt64.toNat_ofNat'] at outside
        simp only [text, codeView] at hi outside
        omega
      rw [store, ite_eq_right ne]
      exact code a lo hi
    obtain ⟨keep,live⟩ := ih (fun v hv => safe v (List.mem_cons_of_mem _ hv)) step
    refine ⟨fun p hp => (keep p hp).trans ?_,live⟩
    exact ite_eq_right (fun (e : p = w.1) => away (e ▸ hp))

theorem fetch (h : Kernel.Admitted i f k) (g : Guard.Keep (BootRAM.pushed f before) m)
    (ticks : TrapReturn.W) (a : UserEntry.Arrival) :
    incoming f m ticks a = some (TrapStart.route (UserEntry.words a) ticks) := by
  cases a with
  | syscall => rfl
  | vector j err ip fl sp r =>
    exact UserEntry.delivery h before j (GuardEnter.gate g j) err ip fl sp r ticks

theorem deliver_ok (h : Kernel.Admitted i f k) (sz : Sizes) (r : Request) (b : Ports.Bank)
    (g : Guard.Keep (BootRAM.pushed f before) m) (intact : PhysicalFetch.intact f m)
    (safe : Apart f r.writes) :
    ∃ t, deliver f r m b = some t ∧ Link f k sz before (resume k r m b) t := by
  obtain ⟨keep,code⟩ := bytes h safe intact
  have installed : Guard.Keep (BootRAM.pushed f before) (pending r m) :=
    fun p hp => (keep p hp).trans (g p hp)
  obtain ⟨post,run,link,saved⟩ := SessionTrap.start h sz (atTrap r m)
    (UserEntry.words r.arrival) (UserEntry.length r.arrival) (UserEntry.intact h r.arrival code)
  let ticks := (readLE (pending r m) TimerWake.tick 8).toBitVec
  obtain ⟨stack,_,ack,_⟩ := UserEntry.acknowledgement r.arrival ticks
  dsimp only [deliver]
  rw [fetch h installed ticks r.arrival]
  simp only [Option.bind_eq_bind, Option.bind_some, UserEntry.dispatch, stack, ack, run, Int.toNat_natCast]
  refine ⟨_,rfl,.inr rfl,rfl,saved.symm,⟨.inside link,rfl,rfl⟩,?_⟩
  intro p hp
  exact (GuardEnter.trap k (pending r m) r.arrival (atTrap r m).f.bp p hp).trans (installed p hp)

end FormLang.Machine.Reenter
