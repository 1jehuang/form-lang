import FormLang.Machine.TickSession
import FormLang.Machine.Ranked

/-!
# From the admitted ELF to a source-independent CPU

The target consumes only the binary and a clock-indexed environment, even
when different programs would divide the instruction stream differently.
The proof samples that same environment at source boundaries. In particular,
the clock is used to **observe** a running machine, not to drive its fetch.
-/
namespace FormLang.Machine.Clocked
open Proc Session Spine CutPulse EndToEnd SourceClock

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World} {n j : Nat} {sz : Sizes}

/-- PC and memory agree exactly, except that a #DE reports the actual
DIV opcode inside the unique statement. In that case all bytes, device
state, event records, and the kind of exception must still agree. -/
structure Reports (f : File) (k : Kernel.Image) (a b : Observation) : Prop where
  ram : b.ram = a.ram
  bank : b.bank = a.bank
  events : b.events = a.events
  point : b.point = a.point ∨ ∃ d ∈ k.sites, ∃ ip q,
    a.point = .inr (.divide d.pc) ∧ b.point = .inr (.divide ip) ∧
    d.pc ≤ ip ∧ ip < d.fall ∧ (PhysicalFetch.view f b.ram).fetch ip = some (.plain .div,q)

private theorem report {a b : AtCPU} (h : Sync f k a b) :
    Reports f k (readCPU a) (readCPU b) := by
  cases h with
  | same => exact ⟨rfl,rfl,rfl,.inl rfl⟩
  | de mem lo hi hit => exact ⟨rfl,rfl,rfl,.inr ⟨_,mem,_,_,rfl,rfl,lo,hi,hit⟩⟩

theorem linked (h : Kernel.Admitted i f k) (sizes : Sized k sz)
    (ok : Defined f k (sampled f k w) n) :
    ∃ a b, Link f k sz w.ram (spec f k (sampled f k w) n) a ∧
      Sync f k a b ∧ BareCPU.execute f w (time f k w n) = some b := by
  induction n with
  | zero =>
    obtain ⟨a,init,link⟩ := ColdStart.linked h sz w.ram w.arg w.cpu w.bank w.cr0
    exact ⟨a,a,link,.same _,by rw [SourceClock.zero,BareCPU.execute,BareCPU.boot,init]; rfl⟩
  | succ n ih =>
    obtain ⟨a,b,link,sync,run⟩ := ih fun j hj => ok j (by omega)
    have allow := ok n (by omega)
    obtain ⟨a',done,link'⟩ := Session.step h sizes link _ allow
    obtain ⟨b',ticks,sync'⟩ := TickSession.advance (env := w.input) (j := time f k w n)
      h sizes link allow sync done
    refine ⟨a',b',link',sync',?_⟩
    rw [SourceClock.next,BareCPU.extend run,ticks]

/-- This includes every returning call, device effect, syscall and
interrupt, user register snapshot, wait and stop. No machine run premise. -/
theorem at_cut (file : Kernel.admit i f = .ok k) (ok : Defined f k (sampled f k w) n) :
    ∃ t, BareCPU.execute f w (time f k w n) = some t ∧
      Reports f k (readSpec (spec f k (sampled f k w) n)) (readCPU t) ∧
      Normal (readCPU t) ∧ PhysicalFetch.intact f (readCPU t).ram ∧
      Guard.Keep (BootRAM.pushed f w.ram) (readCPU t).ram := by
  have h := Kernel.admitted file
  obtain ⟨sz,sizes⟩ := SlotFit.valid h.slots
  obtain ⟨a,b,l,sync,run⟩ := linked h sizes ok
  have res := report sync
  rw [(observed l).1] at res
  obtain ⟨_,norm,text,desc⟩ := EndToEnd.execute file ok
  refine ⟨b,run,res,?_,res.ram.symm ▸ text,?_⟩
  · unfold Normal at norm ⊢
    rcases res.point with eq | ⟨_,_,_,_,_,op,_⟩
    · rwa [eq]
    · rw [op]; trivial
  · rw [res.ram]
    exact desc

/-- No missed decode or hidden stuck state can occur before a cut. -/
theorem earlier {a : AtCPU} (run : BareCPU.execute f w n = some a) (le : j ≤ n) :
    ∃ b, BareCPU.execute f w j = some b := by
  unfold BareCPU.execute at run ⊢
  obtain ⟨t,init,done⟩ := Option.bind_eq_some_iff.mp run
  rw [← Nat.add_sub_of_le le,BareCPU.add] at done
  obtain ⟨b,hit,_⟩ := Option.bind_eq_some_iff.mp done
  rw [init,Option.bind_some]
  exact ⟨b,hit⟩

/-- Stop at the first source-side safety failure. For *arbitrary* input
streams the CPU runs at least this far, and disagreement is impossible
through the endpoint. Failure has a concrete source witness. -/
theorem frontier (file : Kernel.admit i f = .ok k) (w : World) (n : Nat) :
    let u := sampled f k w
    let z := Preflight.first f k u n
    (z.index < n → Ranked.Reason f k z.state (u.input z.index)) ∧
    (∀ j ≤ z.index, ∃ t, BareCPU.execute f w (time f k w j) = some t ∧
      Reports f k (readSpec (spec f k u j)) (readCPU t)) ∧
    ∀ r ≤ time f k w z.index, ∃ t, BareCPU.execute f w r = some t := by
  intro u z
  have interval := (Preflight.frontier file u n).1
  have ok : Defined f k (sampled f k w) z.index := fun j hj => interval.all j (Nat.zero_le _) hj
  obtain ⟨_,run,_⟩ := at_cut file ok
  refine ⟨Ranked.first file u n,?_,fun _ le => earlier run le⟩
  intro j le
  obtain ⟨t,e,r,_⟩ := at_cut (w := w) (n := j) file fun a lt => ok a (Nat.lt_of_lt_of_le lt le)
  exact ⟨t,e,r⟩

end FormLang.Machine.Clocked
