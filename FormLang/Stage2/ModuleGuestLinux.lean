import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestSource
import FormLang.Stage2.GuestCarry

/-!
# Slot 16 native call boundary

Transfer any named path, including a refusal, with its exact ISA cost and
native instruction bounds. `Safe` is an explicit condition on reached Form
instructions. It does not refer to the status or the emitted job stream.
-/
namespace FormLang.Stage2.ModuleGuest
open LinuxSeed
open LinuxExec (Window State Entry Rel Returned Steps view place returnIP)

abbrev named (w : Window) (x : State) := NamedScalar.view 23 (view w x)

abbrev Safe (w : Window) (x : State) :=
  Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x)

variable {bs : Artifact.Bytes} {w : Window} {x y z : State} {q : Cursor} {t : St}
  {start n : Nat}

/-- The same source suffix gives both the ISA and the actual fetched native
prefix. No execution count, cut address or branch trace is supplied. -/
theorem verified_prefix (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (run : Run B.entry (named w x) q t) :
    ∃ a n y u c, address bs 16 = some (imageBase+a) ∧
      Isa.Steps program.code 0 (view w x) (NamedControl.offset B.entry q) u c ∧
      Steps bs w.env a x (place a (NamedControl.offset B.entry q)) y n ∧
      Rel w x u y ∧ NamedScalar.view 23 u = t ∧ 2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨valid,a,g⟩ := verified_guest ok
  obtain ⟨c,path⟩ := run
  obtain ⟨_,u,isa,eq⟩ := path.simulate valid ⟨[],rfl⟩ (s := view w x) rfl
  have trace : Isa.Steps program.code 0 (view w x) (NamedControl.offset B.entry q) u c :=
    isa.cast (by rw [NamedControl.offset,Nat.sub_self]; rfl) rfl rfl
  obtain ⟨n,⟨y,steps,rel⟩,bounds⟩ := g.isa trace safe entry.rel
  exact ⟨a,n,y,u,c,g.address,trace,steps,rel,eq,bounds⟩

structure Invocation (bs : Artifact.Bytes) (w : Window) (x y : State) (t : St) : Prop where
  entry : Entry w x
  execution : ∃ a k u c, address bs 16 = some (imageBase+a) ∧
    NamedControl.Path B.entry B.entry (named w x) B.halt t c ∧
    Isa.Steps program.code 0 (view w x) program.code.length u c ∧
    Steps bs w.env a x returnIP y (k+1) ∧ Returned w x u y a ∧ NamedScalar.view 23 u = t ∧
    2*c.get .instr ≤ k ∧ k ≤ 16*c.get .instr

theorem verified_run (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (run : Run B.entry (named w x) B.halt t) : ∃ y, Invocation bs w x y t := by
  obtain ⟨_,a,g⟩ := verified_guest ok
  obtain ⟨c,path⟩ := run
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨u,trace,eq⟩ := NamedControl.lower_correct lower (s := view w x) path
  obtain ⟨k,reach,bounds⟩ := g.isa trace safe entry.rel
  obtain ⟨y,steps,post⟩ := g.finish reach
  exact ⟨y,entry,a,k,u,c,g.address,path,trace,steps,post,eq,bounds⟩

namespace Invocation

theorem regs (call : Invocation bs w x y t) (i : Fin 23) : (named w y).regs i = t.regs i := by
  obtain ⟨_,_,_,_,_,_,_,_,post,rfl,_⟩ := call.execution
  exact post.regs i.val (by omega)

theorem ram (call : Invocation bs w x y t) (i : Nat) (bound : i < guestWords) :
    (view w y).mem i = t.mem i := by
  obtain ⟨_,_,_,_,_,_,_,_,post,rfl,_⟩ := call.execution
  exact post.ram i bound

theorem at_mem {base : Nat} {xs : List Nat} (call : Invocation bs w x y t)
    (data : SelfHost.At t.mem base xs) (room : base + xs.length ≤ guestWords) :
    SelfHost.At (view w y).mem base xs := by
  obtain ⟨_,_,_,_,_,_,_,_,post,rfl,_⟩ := call.execution
  exact post.at_mem data room

theorem endpoint {ip : Nat} (call : Invocation bs w x y t) (ok : verify bs = true)
    (addr : address bs 16 = some (imageBase+start)) (steps : Steps bs w.env start x ip z n)
    (stop : LinuxExec.Boundary ip) : returnIP = ip ∧ y = z := by
  obtain ⟨a,_,_,_,found,_,_,run,_⟩ := call.execution
  have eq : a = start := Nat.add_left_cancel (Option.some.inj (found.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨here,same,_⟩ := run.boundary_unique file (.inl rfl) steps stop
  exact ⟨here,same⟩

end Invocation

/-- An alternative discharge for a concrete counted execution: the replay
checks fetched instructions and ADD carry, not a proposed guest output. -/
theorem replay_invocation (ok : verify bs = true) (entry : Entry w x)
    (run : Run B.entry (named w x) B.halt t) (addr : address bs 16 = some (imageBase+start))
    (checked : TermGuest.replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ Invocation bs w x y t := by
  obtain ⟨steps,clean⟩ := (TermGuest.replay_iff ok).mp checked
  obtain ⟨_,_,g⟩ := verified_guest ok
  have safe : Safe w x := (g.at_address addr).safe_of_return entry.rel steps clean
  obtain ⟨z,call⟩ := verified_run ok entry safe run
  exact ⟨steps,(call.endpoint ok addr steps (.inl rfl)).2 ▸ call⟩

end FormLang.Stage2.ModuleGuest
