import FormLang.Architecture.ServiceResidentScrubCheck
import FormLang.Architecture.ServiceResidentScrubReplay
import FormLang.Architecture.ServiceResidentScrubTable

/-! The state at any cut on an ordinary path is a particular pair of prefixes
of the zero stores and probes. Code and RAM may be the very same image. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

open ServiceResidentPages (Ready)

variable {b : ByteArray} {s t : S} {n : Nat} {m : Bytes} {c : Bool} {r : Regs}

structure Prefix (b : ByteArray) (m : Bytes) (k : Nat) (u : S) : Prop where
  stores : u.stores.reverse = (writes b).take u.stores.length
  probes : u.probes.reverse = (reads b).take u.probes.length
  bound : u.stores.length + u.probes.length ≤ k
  mem : ram m u.stores = partialWipe b m u.stores.length
  outside : ∀ a, ¬ Written a → ram m u.stores a = m a
  inside : ∀ a, Covers u.stores.reverse a → ram m u.stores a = 0
  kept : Text m → Text (ram m u.stores)
  tables : Ready b (wipe b m) → Ready b (ram m u.stores)
  walks : Ready b (wipe b m) → ∀ tenant a, Written a →
    ∃ L : X86.Leaf, (ServiceResidentPages.walk b (ram m u.stores) tenant a).1 = some L ∧
      L.w ∧ L.u = false ∧ L.frame + a % 4096 = a

theorem frame_of {b s t u rd k j} (h : check b) (m : Bytes)
    (before : Path rd s u k) (after : Path rd u t j)
    (fresh : s.stores = [] ∧ s.probes = []) (done : t.stores = (writes b).reverse)
    (part : ∃ xs, (reads b).reverse = xs ++ t.probes) : Prefix b m k u := by
  obtain ⟨w,⟨ys,probes⟩,_⟩ := after.histories
  rw [done] at w
  obtain ⟨xs,rest⟩ := part
  have p : ∃ zs, (reads b).reverse = zs ++ u.probes := by
    exact ⟨xs ++ ys, by rw [rest,probes,List.append_assoc]⟩
  have cap := before.histories.2.2
  simp only [fresh.1,fresh.2,List.length_nil,Nat.zero_add] at cap
  have mem : ram m u.stores = partialWipe b m u.stores.length := by
    rw [ram,chronology w]; rfl
  refine ⟨chronology w,chronology p,cap,mem,?_,?_,fun text => intact text h _ w,
    fun ready => (mapped_prefix h ready w).1,fun ready => mapped_walk h ready w⟩
  · rw [mem]; exact (prefix_bounds h m _).2
  · intro a inRange
    rw [ram,erase_exact,ite_eq_left inRange]

theorem frame (h : check b) {rd k j} (m : Bytes) {u : S}
    (before : Path rd s u k) (after : Path rd u (final b r c) j)
    (fresh : s.stores = [] ∧ s.probes = []) : Prefix b m k u := by
  have fields (regs : Regs) (ws ps : List Nat) :
      (result b regs ws ps).stores = ws ∧ (∃ xs, ps = xs ++ (result b regs ws ps).probes) :=
    ⟨rfl, ⟨[],rfl⟩⟩
  have f := fields (endRegs (stage r (codeFor c))) (writes b).reverse (reads b).reverse
  exact frame_of h m before after fresh f.1 f.2

/-- After the last store executes there are no more stores. The first probe
therefore cannot observe a partially cleared RAM. -/
theorem serial {rd v k j} (before : Path rd s v k) (after : Path rd v t j)
    (w : v.stores = t.stores) (p : v.probes = s.probes)
    {code : Source} (ok : Intact code t.stores) (i : Nat) (le : i ≤ k+j) :
    ∃ u, run code rd i s = some u ∧ (i ≤ k → u.probes = s.probes) ∧
      (k ≤ i → u.stores = t.stores) := by
  have eq {a b c : S} {l q} (x : Path rd a b l) (y : Path rd b c q)
      (getter : S → List Nat) (grow : ∀ {d e k}, Path rd d e k → ∃ f, getter e = f ++ getter d)
      (same : getter c = getter a) : getter b = getter a := by
    obtain ⟨g,left⟩ := grow x
    obtain ⟨f,right⟩ := grow y
    have len := congrArg List.length same
    rw [right,left,List.length_append,List.length_append] at len
    rw [left,List.length_eq_zero_iff.mp (show g.length = 0 by omega),List.nil_append]
  rcases Nat.lt_or_ge i k with lt | ge
  · obtain ⟨u,h,_,x,y⟩ := before.prefix_run (ok.smaller after.histories.1) (Nat.le_of_lt lt)
    exact ⟨u,h,fun _ => eq x y S.probes (fun q => q.histories.2.1) p,fun e => False.elim (by omega)⟩
  · obtain ⟨u,h,_,x,y⟩ := after.prefix_run ok (show i-k ≤ j by omega)
    have runU : run code rd i s = some u := by
      rw [← Nat.add_sub_of_le ge,run_add,before.execute (ok.smaller after.histories.1)]
      exact h
    refine ⟨u,runU,?_,fun _ => (eq x y S.stores (fun q => q.histories.1) w.symm).trans w⟩
    intro small
    rw [Nat.sub_eq_zero_of_le small,run] at h
    exact (congrArg S.probes (Option.some.inj h)).symm.trans p

#print axioms frame_of
#print axioms frame
#print axioms serial
end FormLang.Architecture.ServiceResidentWipe.Scrub
