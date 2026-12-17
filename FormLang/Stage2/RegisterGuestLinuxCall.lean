import FormLang.Stage2.RegisterGuestIsa

/-!
# The running assembler in a verified Linux image

The entry is the private call boundary, after CALL has pushed its return
word. The prefix includes actual x86 fetches up to a named cut. A complete
call also executes the RET and records the preserved frame and register
bank. Counts are instructions, including padding, not processor cycles.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxSeed
open LinuxExec (Window State Entry Guest Rel Returned Steps view place returnIP)

abbrev named (w : Window) (x : State) := NamedScalar.view 23 (view w x)

/-- Only reached guest additions and load/store addresses are constrained.
This is a predicate on Form instructions, not a second machine run. -/
abbrev Safe (w : Window) (x : State) :=
  Backend.Rv64.ReachableSafe program.code guestWords 0 (view w x)

variable {bs : Artifact.Bytes} {w : Window} {x y z : State} {q : Cursor} {t : St}
  {start n : Nat}

/-- The named file, the independent Sys A seed and the records addressed by
slot 8 all denote one code list. No separately pinned entry point. -/
theorem Linux.verified (ok : verify bs = true) :
    NamedControl.Admitted source.raw program ∧
    Front.parseString registerSeed = some (.asm program.code) ∧
    extract bs 8 = some program.code ∧
    ∃ start, address bs 8 = some (imageBase+start) ∧ Guest bs 8 start program.code := by
  obtain ⟨admitted,get⟩ := verified_code ok
  obtain ⟨a,g⟩ := LinuxExec.verified_guest ok get (by decide)
  exact ⟨admitted,verified_seed ok,get,a,g.address,g⟩

/-- A partial source path reaches the corresponding instruction boundary,
with the whole machine representation still available to resume there. -/
theorem verified_prefix (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (run : Run B.entry (named w x) q t) :
    ∃ a n y u c, address bs 8 = some (imageBase+a) ∧
      Isa.Steps program.code 0 (view w x) (NamedControl.offset B.entry q) u c ∧
      Steps bs w.env a x (place a (NamedControl.offset B.entry q)) y n ∧
      Rel w x u y ∧ NamedScalar.view 23 u = t ∧ 2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr := by
  obtain ⟨_,_,_,a,addr,g⟩ := Linux.verified ok
  obtain ⟨_,u,c,path,eq⟩ := run.reaches ok
  obtain ⟨n,⟨y,steps,rel⟩,bounds⟩ := g.isa path safe entry.rel
  exact ⟨a,n,y,u,c,addr,path,steps,rel,eq,bounds⟩

/-- One named execution, its exact ISA cost and a counted execution of the
extracted native slots. `t` need not be a successful publication. -/
structure Invocation (bs : Artifact.Bytes) (w : Window) (x y : State) (t : St) : Prop where
  entry : Entry w x
  execution : ∃ a k u c, address bs 8 = some (imageBase+a) ∧
    NamedControl.Path B.entry B.entry (named w x) B.halt t c ∧
    Isa.Steps program.code 0 (view w x) program.code.length u c ∧
    Steps bs w.env a x returnIP y (k+1) ∧ Returned w x u y a ∧ NamedScalar.view 23 u = t ∧
    2*c.get .instr ≤ k ∧ k ≤ 16*c.get .instr

theorem verified_run (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (run : Run B.entry (named w x) B.halt t) : ∃ y, Invocation bs w x y t := by
  obtain ⟨admitted,_,_,a,addr,g⟩ := Linux.verified ok
  obtain ⟨c,path⟩ := run
  have lower : NamedControl.lower B.entry = some program.code := admitted.lowered
  obtain ⟨u,trace,eq⟩ := NamedControl.lower_correct lower (s := view w x) path
  obtain ⟨k,reach,bounds⟩ := g.isa trace safe entry.rel
  obtain ⟨y,steps,post⟩ := g.finish reach
  exact ⟨y,entry,a,k,u,c,addr,path,trace,steps,post,eq,bounds⟩

namespace Invocation

/-- The bank stores every declared register, including register zero. -/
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

/-- No different return state is possible, even for another instruction
count. A competing exit(125) endpoint is excluded as well. -/
theorem endpoint {ip : Nat} (call : Invocation bs w x y t) (ok : verify bs = true)
    (addr : address bs 8 = some (imageBase+start)) (steps : Steps bs w.env start x ip z n)
    (stop : LinuxExec.Boundary ip) : returnIP = ip ∧ y = z := by
  obtain ⟨a,_,_,_,found,_,_,run,_⟩ := call.execution
  have eq : a = start := Nat.add_left_cancel (Option.some.inj (found.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨here,same,_⟩ := run.boundary_unique file (.inl rfl) steps stop
  exact ⟨here,same⟩

theorem unique (call : Invocation bs w x y t) (ok : verify bs = true)
    (addr : address bs 8 = some (imageBase+start))
    (steps : Steps bs w.env start x returnIP z n) : y = z :=
  (call.endpoint ok addr steps (.inl rfl)).2

end Invocation

theorem verified_return (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (run : Run B.entry (named w x) B.halt t) (addr : address bs 8 = some (imageBase+start))
    (steps : Steps bs w.env start x returnIP y n) : Invocation bs w x y t := by
  obtain ⟨z,call⟩ := verified_run ok entry safe run
  exact call.unique ok addr steps ▸ call

end FormLang.Stage2.RegisterGuest
