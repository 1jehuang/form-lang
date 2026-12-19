import FormLang.Machine.Clocked
import FormLang.Machine.BetweenSites

/-!
# Whole executions of the installed supervisor

Only the comparison samples the source at different times. The CPU receives
neither the link plan nor the source clock. Every intermediate tick has a
successful fetch or a defined platform transition; only a source boundary
can deliver device events. Ticks are not estimates of elapsed cycles.
-/
namespace FormLang.Machine.Running
open Proc Session Spine CutPulse EndToEnd SourceClock

variable {i : Inputs} {f : File} {k : Kernel.Image} {w : World} {n j : Nat}

def Cut (f : File) (k : Kernel.Image) (w : World) (n : Nat) :=
  ∃ t, BareCPU.execute f w (time f k w n) = some t ∧
    Clocked.Reports f k (readSpec (spec f k (sampled f k w) n)) (readCPU t) ∧
    Normal (readCPU t) ∧ PhysicalFetch.intact f (readCPU t).ram ∧
    Guard.Keep (BootRAM.pushed f w.ram) (readCPU t).ram

def Tick (f : File) (k : Kernel.Image) (w : World) (j : Nat) :=
  ∃ t, BareCPU.execute f w j = some t ∧ PhysicalFetch.intact f (readCPU t).ram ∧
    ∀ n, time f k w n < j → j < time f k w (n+1) →
      t.out.events = [] ∧ t.out.bank = (spec f k (sampled f k w) n).out.bank

structure Faithful (f : File) (k : Kernel.Image) (w : World) : Prop where
  cuts : ∀ n, Cut f k w n
  every : ∀ j, Tick f k w j

private theorem gap (file : Kernel.admit i f = .ok k)
    (ok : Defined f k (sampled f k w) (n+1))
    (lo : time f k w n < j) (hi : j < time f k w (n+1))
    {t} (e : BareCPU.execute f w j = some t) :
    t.out.events = [] ∧ t.out.bank = (spec f k (sampled f k w) n).out.bank ∧
      PhysicalFetch.intact f (readCPU t).ram := by
  have h := Kernel.admitted file
  obtain ⟨sz,sizes⟩ := SlotFit.valid h.slots
  obtain ⟨a,b,link,sync,run⟩ := Clocked.linked (w := w) (n := n) h sizes fun r lr => ok r (by omega)
  let δ := j - time f k w n
  have small : δ < width k (spec f k (sampled f k w) n) := by
    rw [SourceClock.next] at hi; unfold δ; omega
  have more : BareCPU.run f w.input (time f k w n) δ b = some t := by
    rw [← BareCPU.extend run, Nat.add_sub_of_le (Nat.le_of_lt lo)]; exact e
  obtain ⟨quiet,bank,text⟩ := BetweenSites.quiet (env := w.input) (j := time f k w n) h sizes link (ok n (by omega)) sync
    (show 0 < δ from Nat.sub_pos_of_lt lo) small more
  have eq : b.out.bank = a.out.bank := by cases sync <;> rfl
  exact ⟨quiet,bank.trans (eq.trans link.pair.state.symm),text⟩

/-- No behavior is left unchecked between two adjacent source states. -/
theorem through (file : Kernel.admit i f = .ok k)
    (ok : Defined f k (sampled f k w) n) (bound : j ≤ time f k w n) : Tick f k w j := by
  obtain ⟨_,run,_⟩ := Clocked.at_cut file ok
  obtain ⟨t,e⟩ := Clocked.earlier run bound
  have inside : ∀ r, time f k w r < j → j < time f k w (r+1) →
      t.out.events = [] ∧ t.out.bank = (spec f k (sampled f k w) r).out.bank ∧
        PhysicalFetch.intact f (readCPU t).ram := by
    intro r lo hi
    have le : r < n := by
      apply Classical.byContradiction; intro bad
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt bad) with h | h
      · subst r; omega
      · have := strict f k w h; omega
    exact gap file (fun p hp => ok p (by omega)) lo hi e
  refine ⟨t,e,?_,fun r lo hi => ⟨(inside r lo hi).1, (inside r lo hi).2.1⟩⟩
  obtain ⟨r,lo,hi⟩ := between f k w j
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst j
    have le : r ≤ n := by
      apply Classical.byContradiction; intro bad
      have := strict f k w (Nat.lt_of_not_ge bad); omega
    obtain ⟨a,ac,_,_,text,_⟩ := Clocked.at_cut (w := w) (n := r) file fun p hp => ok p (by omega)
    cases Option.some.inj (ac.symm.trans e)
    exact text
  · exact (inside r lt hi).2.2

/-- For arbitrary initial states and input streams: all ticks through the
    last validated boundary, and an actual obstruction if stopped early. -/
theorem checked (file : Kernel.admit i f = .ok k) (w : World) (n : Nat) :
    let u := sampled f k w
    let z := Preflight.first f k u n
    (z.index < n → Ranked.Reason f k z.state (u.input z.index)) ∧
    (∀ r ≤ z.index, Cut f k w r) ∧ (∀ j ≤ time f k w z.index, Tick f k w j) := by
  intro u z
  have a := (Preflight.frontier file u n).1
  have ok : Defined f k (sampled f k w) z.index := fun j hj => a.all j (Nat.zero_le _) hj
  exact ⟨Ranked.first file u n,fun _ hr => Clocked.at_cut file (fun p hp => ok p (by omega)),
    fun _ hj => through file ok hj⟩

/-- Infinite refinement with source-only obligations. Neither termination,
    machine safety nor a target execution is an input. -/
theorem execution (file : Kernel.admit i f = .ok k)
    (depth : ∀ j, Access.Limited k (spec f k (sampled f k w) j))
    (addresses : ∀ j, Access.Separated f k (spec f k (sampled f k w) j) ((sampled f k w).input j)) :
    Faithful f k w := by
  have ok : ∀ n, Defined f k (sampled f k w) n :=
    fun _ => Ranked.safe file (fun j _ => depth j) (fun j _ => addresses j)
  refine ⟨fun n => Clocked.at_cut file (ok n), ?_⟩
  intro j
  obtain ⟨n,_,hi⟩ := between f k w j
  exact through file (ok (n+1)) (Nat.le_of_lt hi)

end FormLang.Machine.Running
