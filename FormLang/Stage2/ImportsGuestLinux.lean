import FormLang.Stage2.ImportsGuestSource
import FormLang.Stage2.ImportsGuestRun

/-!
# Fetched execution of the slot 9 resolver

The input machine is the private Linux entry after CALL. `Safe` concerns
reached instruction operands and addresses. It says nothing about control
flow terminating or the resolver's output. Both the selected address and
all instructions are obtained from production verification of the image.
-/
namespace FormLang.Stage2.ImportsGuest
open LinuxSeed
open LinuxExec (Window State Entry Returned Steps view returnIP)

abbrev named (w : Window) (x : State) := NamedScalar.view 19 (view w x)

abbrev Safe (w : Window) (x : State) :=
  Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x)

variable {bs : Artifact.Bytes} {w : Window} {x y z : State} {q : Cursor} {t : St}
  {start n : Nat}

/-- Prefix reachability, even for intermediate scanner and DFS cursors. -/
theorem Run.reaches {s : Isa.MSt} (run : Run B.entry (NamedScalar.view 19 s) q t)
    (ok : verify bs = true) : NamedControl.Here B.entry q ∧
    ∃ u c, Isa.Steps program.code 0 s (NamedControl.offset B.entry q) u c ∧
      NamedScalar.view 19 u = t := by
  obtain ⟨c,path⟩ := run
  obtain ⟨there,u,steps,eq⟩ := path.simulate (verified_guest ok).1 ⟨[],rfl⟩ (s := s) rfl
  exact ⟨there,u,c,steps.cast (by rw [NamedControl.offset,Nat.sub_self]; rfl) rfl rfl,eq⟩

/-- The returned frame, bank, and RAM are tied to the very same named
path and ISA trace. The final instruction is RET, counted separately. -/
structure Invocation (bs : Artifact.Bytes) (w : Window) (x y : State) (t : St) : Prop where
  entry : Entry w x
  execution : ∃ a k u c, address bs 9 = some (imageBase+a) ∧
    NamedControl.Path B.entry B.entry (named w x) B.halt t c ∧
    Isa.Steps program.code 0 (view w x) program.code.length u c ∧
    Steps bs w.env a x returnIP y (k+1) ∧ Returned w x u y a ∧ NamedScalar.view 19 u = t ∧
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

theorem regs (call : Invocation bs w x y t) (i : Fin 19) : (named w y).regs i = t.regs i := by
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

/-- No alternate return or trap endpoint, even at a different count. -/
theorem endpoint {ip : Nat} (call : Invocation bs w x y t) (ok : verify bs = true)
    (addr : address bs 9 = some (imageBase+start)) (steps : Steps bs w.env start x ip z n)
    (stop : LinuxExec.Boundary ip) : returnIP = ip ∧ y = z := by
  obtain ⟨a,_,_,_,found,_,_,run,_⟩ := call.execution
  have eq : a = start := Nat.add_left_cancel (Option.some.inj (found.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨here,same,_⟩ := run.boundary_unique file (.inl rfl) steps stop
  exact ⟨here,same⟩

end Invocation
end FormLang.Stage2.ImportsGuest
