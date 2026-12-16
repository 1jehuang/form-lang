import FormLang.Architecture.ServiceResidentScrubGuard
import FormLang.Architecture.ServiceResidentScrubWords
import FormLang.Architecture.ServiceResidentScrubCached

/-! Return and timer entries use the actual register file and RAM, with no reload.
The initial interrupt flag is arbitrary. The reader can deviate during observation. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

open Backend.X64
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)

structure Linked (w : XSt) (pc : Nat) (clean : Bool) (k : Nat) : Prop where
  text : Text (bytes w)
  steps : ∀ ie, Execution elf (ram (bytes w)) (bytes w)
    (start pc w.r w.zf w.df ie) w.r clean k
  scan : ∀ ie rd, Path rd (start pc w.r w.zf w.df ie)
    (scanStart elf w.r clean) (k-10267)
  length : 10267 ≤ k

structure Mapped (w : XSt) (pc : Nat) (clean : Bool) (k : Nat) : Prop extends
    Linked w pc clean k where
  ready : Ready elf (bytes w)

variable {w : XSt} {pc k : Nat} {clean : Bool}

theorem ret_link (t : Text (bytes w)) (eax : w.r 0 = if clean then 1 else 0) :
    Linked w 0x1003da clean (cost clean) := by
  have c : accepted w.r = clean := by rw [accepted,eax]; cases clean <;> rfl
  rw [← c]
  refine ⟨t, unified Return.wipeCode t w.r w.zf w.df, ?_,by unfold cost; split <;> decide⟩
  intro ie rd
  have bill (c : Bool) : cost c - 10267 = (if c then 3 else 2) + 10254 := by
    cases c <;> rfl
  rw [bill]
  exact (routed rd w.r w.zf w.df ie).trans (prepare Return.wipeCode rd w.r _ w.df ie _)

theorem direct_link (t : Text (bytes w)) : Linked w 0x100629 false 20521 := by
  have code := intact t Return.wipeCode
  exact ⟨t, fun ie => direct_run Return.wipeCode code _ w.r w.zf w.df ie false,
    fun ie rd => prepare Return.wipeCode rd w.r w.zf w.df ie false, by decide⟩

theorem Linked.observer (p : Linked w pc clean k) (ie : Bool) (rd : Reader) :
    ∀ v, Outputs (ram (bytes w)) rd (start pc w.r w.zf w.df ie) v ↔
      observe elf clean (rd (writes elf).reverse) = some v :=
  outputs Return.wipeCode (intact p.text Return.wipeCode) (p.scan ie rd)

/-- For any supplied answers, including missing operands. The last projected
state after stores is not necessarily an OUT. -/
theorem Linked.guard (p : Linked w pc clean k) (ie : Bool) (rd : Reader) :
    ∃ n t, Guard elf (bytes w) rd (start pc w.r w.zf w.df ie) (k-10267) clean n t ∧
      k-10267+n ≤ k := by
  obtain ⟨n,t,run⟩ := guard_run Return.wipeCode p.text ⟨rfl,rfl⟩ (p.scan ie rd)
  have := run.bill.bound
  have := p.length
  exact ⟨n,t,run,by omega⟩

theorem Linked.clean_iff (p : Linked w pc clean k) (ie : Bool) (rd : Reader) :
    Outputs (ram (bytes w)) rd (start pc w.r w.zf w.df ie) 0x10 ↔
    clean ∧ ∀ a ∈ reads elf, rd (writes elf).reverse a = some 0 := by
  rw [p.observer, ServiceResidentWipe.clean_iff Return.wipeCode]

theorem Linked.noSuccess (p : Linked w pc false k) (ie : Bool) (rd : Reader) :
    ¬ Outputs (ram (bytes w)) rd (start pc w.r w.zf w.df ie) 0x10 := by
  simp [p.clean_iff]

theorem Mapped.cuts (p : Mapped w pc clean k) (ie : Bool) (j : Nat) (le : j ≤ k) :
    ∃ u, run (ram (bytes w)) (live (bytes w)) j (start pc w.r w.zf w.df ie) = some u ∧
      Prefix elf (bytes w) j u ∧ Text (ram (bytes w) u.stores) ∧
      Ready elf (ram (bytes w) u.stores) ∧ (j < k → u.out = none) ∧
      ∀ tenant a, Written a → ∃ L : X86.Leaf,
        (ServiceResidentPages.walk elf (ram (bytes w) u.stores) tenant a).1 = some L ∧
          L.w ∧ L.u = false ∧ L.frame + a % 4096 = a := by
  obtain ⟨u,run,_,pre,silent,_⟩ := (p.steps ie).cuts j le
  have pages := (same_pages Return.wipeCode).mpr p.ready
  exact ⟨u,run,pre,pre.kept p.text,pre.tables pages,silent,pre.walks pages⟩

theorem Mapped.every (p : Mapped w pc clean k) {ie rd j u}
    (ran : run (ram (bytes w)) rd j (start pc w.r w.zf w.df ie) = some u) :
    j ≤ k ∧ Prefix elf (bytes w) j u ∧ Text (ram (bytes w) u.stores) ∧
      Ready elf (ram (bytes w) u.stores) ∧ (j ≤ k-10267 → u.probes = []) ∧
      (k-10267 ≤ j → ram (bytes w) u.stores = wipe elf (bytes w)) := by
  obtain ⟨n,t,g,bound⟩ := p.guard ie rd
  obtain ⟨pre,_,_,before,after⟩ := g.cuts j u ran
  have pages := (same_pages Return.wipeCode).mpr p.ready
  refine ⟨Nat.le_trans ((g.exact j).mp ⟨u,ran⟩) bound, pre, pre.kept p.text,
    pre.tables pages,before,?_⟩
  intro le
  rw [after le, ← g.stores]
  exact g.cleared.1

/-- Final visible state is independent of the contents erased and the input
registers if the status agrees. Does not identify timings or read histories. -/
theorem Linked.agree {w' pc' clean' k' ie ie' rd rd' j j' u u' v}
    (p : Linked w pc clean k) (p' : Linked w' pc' clean' k')
    (l : run (ram (bytes w)) rd j (start pc w.r w.zf w.df ie) = some u)
    (r : run (ram (bytes w')) rd' j' (start pc' w'.r w'.zf w'.df ie') = some u')
    (out : u.out = some (0xf4,v)) (out' : u'.out = some (0xf4,v))
    (same : ∀ a, ¬ Written a → bytes w a = bytes w' a) : Visible (bytes w) (bytes w') u u' := by
  obtain ⟨_,_,left,_⟩ := p.guard ie rd
  obtain ⟨_,_,right,_⟩ := p'.guard ie' rd'
  obtain ⟨_,rfl,first⟩ := left.written l out
  obtain ⟨_,rfl,second⟩ := right.written r out'
  exact Last.agree Return.wipeCode first second left.stores right.stores same

#print axioms Linked.agree
#print axioms Mapped.every
#print axioms Linked.guard
#print axioms Linked.observer
#print axioms ret_link
#print axioms direct_link
#print axioms Linked.clean_iff
#print axioms Linked.noSuccess
#print axioms Mapped.cuts
end FormLang.Architecture.ServiceResidentWipe.Scrub
