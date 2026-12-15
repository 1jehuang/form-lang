import FormLang.Architecture.ServicePlatformVoluntaryPath
import FormLang.Architecture.ServicePlatformVoluntaryReady
import FormLang.Architecture.ServicePlatformVoluntaryImage
import FormLang.Architecture.ServicePlatformVoluntaryNative
import FormLang.Architecture.ServicePlatformVoluntaryPeer
import FormLang.Architecture.ServicePlatformVoluntaryEvent

/-! One synchronous yield, from interrupt delivery to the restored peer. -/
namespace FormLang.Architecture.ServicePlatformVoluntary
open Backend.X64 Backend.X64ShippedPaired BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformFrontStep (start)
open ServicePlatformVoluntaryInput (cpu)
open ServicePlatformVoluntaryRegs (exit)
open ServicePlatformVoluntaryRun (run)
open ServicePlatformVoluntaryPeer (Same)
variable {o q out : Output} {e : Event} {i : Bool} {w v : XSt}

/-- The dispatcher is reached by execution, not by replacing its arguments.
The old projection is used only to compare what the peer restore consumes. -/
structure Passed (o : Output) (e : Event) (w v : XSt) (i : Bool) : Prop where
  path : ∀ lsr, run lsr e.ram 80 (start (cpu i o e)) = some ⟨v,0x100337,0,[]⟩
  root : v.m.cr3 = w.m.cr3
  pick : v.r 0 = w.r 0
  bytes : byte v = byte w

theorem execute (s : ServicePlatformYieldState.State o e i)
    (d : ServicePlatformYieldDispatch.Dispatched o e w i) : ∃ v, Passed o e w v i := by
  obtain ⟨c,h⟩ := ServicePlatformYieldCall.enter_at s
  obtain ⟨r,reg,root,align,peer,code⟩ := ServicePlatformVoluntaryReady.ready s h
  have pre := ServicePlatformVoluntaryPath.path s
  generalize exit (cpu i o e) = a at r reg root align peer code pre
  obtain ⟨z,path,ra,sel,pc,_⟩ := ServicePlatformYieldNative.execute_at i staged_paired r peer
  have tail := ServicePlatformVoluntaryDispatch.raw s.live.text r code path ra pc
  have prev : w.m.cr3 = c.args.m.cr3 := by
    rw [h.projected]
    exact ServicePlatformVoluntaryDispatch.root d
  refine ⟨BootCallSite.reload BootCallSite.service z, ?_, (tail (fun _ => 0)).2.trans (root.trans prev.symm),
    sel.trans d.selected.symm, ServicePlatformVoluntaryImage.bytes s d h r reg align path sel⟩
  intro lsr
  have last := ServicePlatformVoluntaryRun.extend (tail lsr).1
  have all := ServicePlatformVoluntaryPath.join (pre lsr) last 80 rfl
  exact all

def accept (i : Bool) (o : Output) (e : Event) (fuel : Nat) : Option XSt := do
  let u ← run (fun _ => 0) e.ram fuel (start (cpu i o e))
  guard (u.pc = 0x100337)
  return u.x

theorem accepted (p : Passed o e w v i) (j : Nat) :
    accept i o e j = if j = 80 then some v else none := by
  have path := p.path (fun _ => 0)
  by_cases ok : j = 80
  · subst j
    simp [accept,path,guard]
  rw [ite_eq_right ok]
  unfold accept
  cases eq : run (fun _ => 0) e.ram j (start (cpu i o e)) with
  | none => rfl
  | some u =>
    have bad : u.pc ≠ 0x100337 := fun hit =>
      ok ((ServicePlatformVoluntaryRun.exact path rfl j).mp ⟨_,eq,hit⟩)
    simp [guard,bad]

def next (i : Bool) (o : Output) (scratch : Sys.X86Trap.St) (gf : Nat → Nat)
    (fuel : Nat) : Option Output := do
  let e ← ServicePlatformIntRun.runAt i o gf
  let v ← accept i o e fuel
  ServicePlatformPeerResume.runAt (!i) v scratch

theorem restore {scratch gf} (a : Same q o) (h : ServicePlatformIntRun.runAt i o gf = some e)
    (p : Passed o e w v i) (t : ServicePlatformPeerResume.runAt (!i) w scratch = some out) :
    ∃ u, Same u out ∧ ∀ j, next i q scratch gf j = if j = 80 then some u else none := by
  obtain ⟨u,ok,same⟩ := ServicePlatformVoluntaryPeer.resume p.root p.pick p.bytes t
  have eq : ∀ j, accept i q e j = accept i o e j := by
    intro j
    simp only [accept,ServicePlatformVoluntaryEvent.cpu a i e]
  refine ⟨u,same,?_⟩
  intro j
  simp only [next,ServicePlatformVoluntaryEvent.deliver a i gf,h,Option.bind_eq_bind,Option.bind_some,eq,accepted p]
  split
  · exact ok
  · rfl

#print axioms execute
#print axioms accepted
#print axioms restore
end FormLang.Architecture.ServicePlatformVoluntary
