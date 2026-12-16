import FormLang.Architecture.ServiceResidentScrubOutput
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
  observer : ∀ ie rd v, Outputs (ram (bytes w)) rd (start pc w.r w.zf w.df ie) v ↔
    observe elf clean (rd (writes elf).reverse) = some v

structure Mapped (w : XSt) (pc : Nat) (clean : Bool) (k : Nat) : Prop extends
    Linked w pc clean k where
  ready : Ready elf (bytes w)

variable {w : XSt} {pc k : Nat} {clean : Bool}

theorem ret_link (t : Text (bytes w)) (eax : w.r 0 = if clean then 1 else 0) :
    Linked w 0x1003da clean (cost clean) := by
  have c : accepted w.r = clean := by rw [accepted,eax]; cases clean <;> rfl
  rw [← c]
  refine ⟨t, unified Return.wipeCode t w.r w.zf w.df, ?_⟩
  intro ie rd
  exact outputs Return.wipeCode (intact t Return.wipeCode)
    ((routed rd w.r w.zf w.df ie).trans (prepare Return.wipeCode rd w.r _ w.df ie _))

theorem direct_link (t : Text (bytes w)) : Linked w 0x100629 false 20521 := by
  have code := intact t Return.wipeCode
  exact ⟨t, fun ie => direct_run Return.wipeCode code _ w.r w.zf w.df ie false,
    fun ie rd => outputs Return.wipeCode code (prepare Return.wipeCode rd w.r w.zf w.df ie false)⟩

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

#print axioms ret_link
#print axioms direct_link
#print axioms Linked.clean_iff
#print axioms Linked.noSuccess
#print axioms Mapped.cuts
end FormLang.Architecture.ServiceResidentWipe.Scrub
