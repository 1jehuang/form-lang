import FormLang.Architecture.ServiceResidentPrimeHandoff
import FormLang.Architecture.ServiceResidentPrimeNoninterference
import FormLang.Architecture.ServiceResidentPrimeWalk
import FormLang.Architecture.ServiceResidentPrimeGreet
import FormLang.Architecture.ServiceResidentPrimeLoad

/-! A single linked CALL and initialization from the post-probe state. All
prefixes are resumable. Mapping facts are separate fresh walks, not inserted
into the trace. The ending PC is the greeting loop, not a machine halt. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64 Sys.KResident
open ServiceLoader (block)

structure Cut (x : XSt) (k : Nat) (v u : S) : Prop where
  taken : run k (start x) = some v
  resume : run (1419-k) v = some u
  frame : Keeps x.m.mem v.mem
  live : Text (image v.mem)
  data : block (image v.mem) 0x1007c0 7 = "FORM16\n".toUTF8.toList
  loop : block (image v.mem) 0x11e1e2 greetingCode.length = greetingCode
  ready : ServiceResidentPages.Ready resident (image v.mem)
  supervisor : ∀ (t : Sys.KBootPages.Tenant) (a : Nat), a < 0x200000 ∨ Scheduler.GP a →
    ∃ l : X86.Leaf, (ServiceResidentPages.walk resident (image v.mem) t a).1 = some l ∧
      l.w ∧ l.u = false ∧ l.frame + a % 4096 = a

structure Setup (x : XSt) (u : S) : Prop where
  actual : run 1419 (start x) = some u
  boundary : u.pc = 0x11e1e2 ∧ u.sp = 0x11b018 ∧ u.di = 0x1007c0 ∧ u.mem 0x11b018 = 0x1003da
  cost : ∀ k, (∃ v, run k (start x) = some v ∧ v.pc = 0x11e1e2) ↔ k = 1419
  cuts : ∀ k, k ≤ 1419 → ∃ v, Cut x k v u
  ring : Scheduler.Table {x with m := {x.m with mem := u.mem}} (Sys.Kernel.rec 15) 0
  initial : ServiceResident.Abort.Early.entry x = arrive x u
  live : ∀ {h : Header}, h.Valid → Controller.start x h = resumed x u h

theorem setup {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : Setup x (finish (start x)) := by
  have text := armed boot
  have stack := boot.armed.stack
  have p := path (start x) rfl stack
  have exec := p.run_eq text
  refine ⟨exec,⟨rfl,rfl,rfl,return_slot x stack⟩,exact exec rfl,?_,table x stack,
    early x stack,continued boot.armed⟩
  intro k le
  obtain ⟨v,taken,frame,keep,left⟩ := p.prefix_run text k le
  exact ⟨v,taken,left,frame,keep,greeting boot frame,code boot frame,
    pages boot.armed frame,mapped boot.armed frame⟩

/-- Equal fuel gives identical control and stack positions, not equal caller data. -/
theorem parallel {r c p x r' c' p' y} (a : Startup.Run r c p x) (b : Startup.Run r' c' p' y)
    (k : Nat) (le : k ≤ 1419) :
    ∃ u v, run k (start x) = some u ∧ run k (start y) = some v ∧ u.pc = v.pc ∧ u.sp = v.sp :=
  synchronized (s := start x) (t := start y) rfl rfl a.armed.stack b.armed.stack
    (armed a) (armed b) k le

#print axioms setup
#print axioms parallel
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
