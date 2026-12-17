import FormLang.Stage2.RegisterGuestCompile
import FormLang.Stage2.RegisterGuestLinux
import FormLang.Stage2.HostPathScan

/-!
# Fetched execution of registers.form on Linux

Only the observed header at RET determines the two slices. On a late
failure the split may still be nonzero, but publication is impossible.
Neither a sequence of instructions nor a successful guest status is an
input to the forward simulation. The measured replay alternative checks
control flow and ADD carry, not an expected assembler output.
-/
namespace FormLang.Stage2.RegisterGuest
open LinuxExec (State Window Entry stage view Steps returnIP)
open LinuxSeed (verify address imageBase)
open NamedScalar (sysA)
open NamedParse (Bytes)
open SelfHost (At)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {xs ws text : Bytes}
  {p : NamedControl.Program} {q : NamedVector.Program} {code : List Isa.Instr} {n a : Nat}

def packet (m : Nat → Nat) : Option (Bytes × Bytes) :=
  let cut := m 524285
  let last := m 524287
  if cut < last then
    some (HostPath.cells m 1048576 cut, HostPath.cells m (1048576 + cut) (last - cut))
  else none

theorem packet_zero {m : Nat → Nat} (bad : m 524287 = 0) : packet m = none := by
  simp [packet,bad]

private theorem cells {m : Nat → Nat} (h : At m a xs) : HostPath.cells m a xs.length = xs := by
  apply List.ext_getElem (by simp [HostPath.cells])
  intro i _ hi
  simpa only [HostPath.cells,List.getElem_map,List.getElem_range] using h i hi

theorem Emit.Finished.packet {s : St} (out : Emit.Finished ws (sysA code) code s) :
    RegisterGuest.packet s.mem = some (ws,sysA code) := by
  have pos : 0 < (sysA code).length := by exact Nat.zero_lt_succ _
  obtain ⟨metaData,body⟩ := SelfHost.Stage1.At_append.mp out.bytes
  rw [RegisterGuest.packet,out.split,out.total,List.length_append]
  simp only [ite_eq_left (show ws.length < ws.length + (sysA code).length by omega),
    Nat.add_sub_cancel_left,cells metaData,cells body]

abbrev staged (w : Window) (x : State) (xs : Bytes) := stage w x 524288 (xs ++ [0])

/-- The same finite run provides the post-RET packet, patched instruction
rows, native count, named path and ISA path. -/
structure Native (bs : Artifact.Bytes) (w : Window) (x y : State) (xs ws : Bytes)
    (code : List Isa.Instr) : Prop where
  input : At (view w x).mem 524288 (xs ++ [0])
  fetched : ∃ t, Invocation bs w x y t ∧ Emit.Finished ws (sysA code) code t
  result : Emit.Finished ws (sysA code) code (named w y)
  read : packet (view w y).mem = some (ws,sysA code)

def Produced (xs ws : Bytes) (code : List Isa.Instr) :=
  (∃ p, NamedControl.Admitted xs p ∧ ws = [] ∧ code = p.code) ∨
  (∃ q, NamedVector.Admitted xs q ∧ ws = q.records ∧ code = Simd.Relocation.reserve q.image)

namespace Produced
variable (src : Produced xs ws code)
include src

theorem span : NamedParse.Span xs := by
  rcases src with ⟨_,ok,_⟩|⟨_,ok,_⟩
  · exact ok.1.1
  · exact ok.parsed.1

theorem assemble {s : St} (input : At s.mem 524288 (xs ++ [0])) :
    ∃ t, Run B.entry s B.halt t ∧ Emit.Finished ws (sysA code) code t := by
  rcases src with ⟨_,ok,rfl,rfl⟩|⟨_,ok,rfl,rfl⟩
  · exact compile_scalar ok input
  · exact compile_vector ok input

theorem verified (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (input : At (view w x).mem 524288 (xs ++ [0])) : ∃ y, Native bs w x y xs ws code := by
  obtain ⟨t,path,out⟩ := src.assemble (s := named w x) input
  obtain ⟨y,call⟩ := verified_run ok entry safe path
  exact ⟨y,input,⟨t,call,out⟩,call.finished out,(call.finished out).packet⟩

theorem execute (ok : verify bs = true) (entry : Entry w x) (safe : Safe w (staged w x xs)) :
    ∃ y, Native bs w (staged w x xs) y xs ws code := by
  obtain ⟨start,input⟩ := install_span entry src.span
  exact src.verified ok start safe input

theorem replay (ok : verify bs = true) (entry : Entry w x) (slot : address bs 8 = some (imageBase+a))
    (actual : TermGuest.replay bs w.env n a (staged w x xs) = some y) :
    Steps bs w.env a (staged w x xs) returnIP y n ∧ Native bs w (staged w x xs) y xs ws code := by
  obtain ⟨start,input⟩ := install_span entry src.span
  obtain ⟨t,path,out⟩ := src.assemble input
  obtain ⟨steps,call⟩ := replay_invocation ok start path slot actual
  exact ⟨steps,input,⟨t,call,out⟩,call.finished out,(call.finished out).packet⟩

end Produced


/-- In particular, the assembler reassembles its own source to the same
instruction list as the separately named seed and verified guest slot.
This is instruction identity, not equality of decimal whitespace. -/
theorem self_compile (ok : verify bs = true) (entry : Entry w x) (safe : Safe w (staged w x source.raw)) :
    ∃ y text, Native bs w (staged w x source.raw) y source.raw [] program.code ∧
      packet (view w y).mem = some ([],text) ∧ Front.parse text = some (.asm program.code) ∧
      Front.parseString LinuxSeed.registerSeed = some (.asm program.code) ∧
      LinuxSeed.extract bs 8 = some program.code := by
  obtain ⟨admitted,slot⟩ := verified_code ok
  have made : Produced source.raw [] program.code := .inl ⟨_,admitted,rfl,rfl⟩
  obtain ⟨y,native⟩ := made.execute ok entry safe
  exact ⟨_,_,native,native.read,NamedScalar.parse_sysA _,verified_seed ok,slot⟩

end FormLang.Stage2.RegisterGuest
