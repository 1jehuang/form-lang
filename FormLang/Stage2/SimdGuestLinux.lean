import FormLang.Stage2.SimdGuestPort
import FormLang.Stage2.SimdGuestSource
import FormLang.Stage2.SimdGuestAddress

/-!
# The host-mode module embedded in the checked Linux seed

The slot address, every executed row and the RET bytes come from one
verified ELF. There is no `Guest.noPort` claim for this module. The address
invariant, not any assumed port behavior, discharges the extra store path.
-/
namespace FormLang.Stage2.SimdGuest.Host
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (State Block Steps place ops returnIP)
open Isa (Instr MSt Res)
open Backend.Rv64 (Safe ReachableSafe)

structure Installed (bs : Bytes) (start : Nat) : Prop where
  module : ∃ b pre, decode bs = some b ∧ Embedded bs b pre ⟨37,program.code⟩ ∧ start = offset pre

variable {bs : Bytes} {start : Nat} {w : Window} {initial x : State} {s t : MSt}
  {pc dst : Int} {i : Instr} {c : Cost Res}

theorem installed (ok : verify bs = true) : ∃ start, Installed bs start := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨pre,_,order⟩ := List.append_of_mem ((extract_exact file).mp (verified_code ok).2)
  exact ⟨_,⟨_,pre,file,embedded file order,rfl⟩⟩

theorem Installed.address (g : Installed bs start) :
    LinuxSeed.address bs 37 = some (imageBase + start) := by
  obtain ⟨_,_,_,e,rfl⟩ := g.module
  exact e.address

private theorem ret_at {b pre} {code : List Instr} (e : Embedded bs b pre ⟨37,code⟩) :
    Block bs (place (offset pre) code.length) [.ret] := LinuxExec.return_block e

theorem Installed.ret (g : Installed bs start) : Block bs (place start program.code.length) [.ret] := by
  obtain ⟨_,_,_,e,rfl⟩ := g.module
  exact ret_at e

theorem Installed.fetched (g : Installed bs start) (f : Isa.fetch program.code pc = some i) :
    supported i = true ∧ inRange pc.toNat program.code.length i = true ∧
    2560 ≤ place start pc ∧
    slice bs (place start pc) 40 = bytes (slot true (place start pc) i).words := by
  obtain ⟨_,_,_,e,rfl⟩ := g.module
  obtain ⟨_,lt,read⟩ := Isa.fetch_some f
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at read
  obtain ⟨ok,range,lo,_,wire⟩ := e.instruction pc.toNat lt
  subst i
  exact ⟨ok,range,lo,wire⟩

def ticks (s : MSt) : Instr → Nat
  | .basic (.st ..) => 7
  | inst => LinuxExec.ticks s inst

theorem ticks_bounds (ok : supported i = true) (s : MSt) :
    2 ≤ ticks s i ∧ ticks s i ≤ 16 := by
  have ordinary := LinuxExec.ticks_bounds ok s
  cases i with
  | basic b => cases b <;> first | exact ordinary | (change 2 ≤ 7 ∧ 7 ≤ 16; decide)
  | bz | jmp => exact ordinary

private theorem slot_step {count : Nat} (ok : supported i = true)
    (range : inRange pc.toNat count i = true) (lo : 2560 ≤ place start pc)
    (wire : slice bs (place start pc) 40 = bytes (slot true (place start pc) i).words)
    (nonneg : 0 ≤ pc) (rel : Rel w initial s x) (safe : Safe guestWords i s)
    (high : ∀ a b, i = .basic (.st a b) → 9999 < s.regs a) :
    Reaches bs w initial (place start pc) x (place start (Isa.stepI i pc s).1)
      (Isa.stepI i pc s).2.1 (ticks s i) := by
  cases i with
  | basic b =>
    simp only [Isa.stepI,LinuxExec.place_next start nonneg]
    cases b with
    | st a b => exact storeWord lo ok wire rel safe (high a b rfl)
    | li a v =>
      have code := LinuxExec.block lo ok wire
      simp only [supported,decide_eq_true_eq] at ok
      exact literal code rel ok.1 ok.2
    | add a b c =>
      have code := LinuxExec.block lo ok wire
      simp only [supported,decide_eq_true_eq] at ok
      exact add code rel ok.1 ok.2.1 ok.2.2 safe
    | sub a b c =>
      have code := LinuxExec.block lo ok wire
      simp only [supported,decide_eq_true_eq] at ok
      exact sub code rel ok.1 ok.2.1 ok.2.2
    | ld a b =>
      have code := LinuxExec.block lo ok wire
      simp only [supported,decide_eq_true_eq] at ok
      exact loadWord code rel ok.1 ok.2 safe
    | fence =>
      have code := LinuxExec.block lo ok wire
      rw [ops] at code
      exact ⟨x,.step code.head rfl (code.tail.skip (by decide) _ _),rel⟩
    | ldw | stw => contradiction
  | bz a d =>
    have code := LinuxExec.block lo ok wire
    simp only [supported,inRange,decide_eq_true_eq] at ok range
    exact branch code rel ok.1 ok.2 nonneg (by omega)
  | jmp d =>
    have code := LinuxExec.block lo ok wire
    simp only [supported,inRange,decide_eq_true_eq] at ok range
    rw [ops] at code
    obtain ⟨before,edge⟩ := code.nops w.env x
    exact ⟨x,before.trans (edge.one (LinuxExec.relocated ok nonneg (by omega) start x)),rel⟩

/-- A counted Form execution. No additional hypothesis for the port:
`Address.step` advances the lower-bound invariant along the actual edge. -/
theorem Installed.isa (g : Installed bs start)
    (src : Isa.Steps program.code pc s dst t c)
    (safe : ReachableSafe program.code guestWords pc s) (high : Address.High pc s)
    (rel : Rel w initial s x) :
    ∃ n, Reaches bs w initial (place start pc) x (place start dst) t n ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  induction src generalizing x with
  | refl => exact ⟨0,⟨_,.refl,rel⟩,by simp,by simp⟩
  | @step p state op p' state' cost _ _ _ f step _ ih =>
    obtain ⟨ok,range,lo,wire⟩ := g.fetched f
    obtain ⟨noPort,there⟩ := Address.step high f
    have first := slot_step ok range lo wire (Isa.fetch_some f).1 rel (safe .refl f) noPort
    rw [step] at first there
    obtain ⟨y,path,mid⟩ := first
    obtain ⟨n,rest,lower,upper⟩ := ih (fun h get => safe (.step f step h) get) there mid
    have count := Isa.stepI_instr op p state
    rw [step] at count
    have bounds := ticks_bounds ok state
    refine ⟨_,rest.pre path,?_⟩
    rw [Cost.add_get, show cost.get .instr = 1 from count]
    omega

/-- The Form record count excludes RET. The x86 run includes it. -/
theorem Installed.complete (g : Installed bs start) (entry : Entry w x)
    (src : Isa.Steps program.code 0 (view w x) program.code.length t c)
    (safe : ReachableSafe program.code guestWords 0 (view w x)) :
    ∃ n y, Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨n,⟨u,path,rel⟩,bounds⟩ := g.isa src safe (Address.initial _) entry.rel
  exact ⟨n,_,path.trans (Host.ret g.ret rel.toEntry),rel.returned start,bounds⟩

end FormLang.Stage2.SimdGuest.Host
