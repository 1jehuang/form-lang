import FormLang.Stage2.HostPortAction
import FormLang.Stage2.LinuxSeedSource

/-!
# Service endpoints in the checked launcher

The service is trusted to run from dispatch to its command-specific exit,
not past it. `Landing` gives the allowed RET instruction for each command.
A nested invocation has to name a real module in this very image. The
transfer cases distinguish zero counts (no width test), width eight and
both narrowing/widening directions. No route on an invalid width is added.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (Block)

inductive Landing (bs : Bytes) (ev : Event) : Nat → Prop where
  | reset : ev.command = 1 → Landing bs ev 0x2c8
  | log : ev.command = 2 ∨ ev.command = 3 → Landing bs ev 0x2a8
  | system : ev.command = 4 → Landing bs ev 0x2ef
  | done : ev.command = 5 ∨ ev.command = 6 → ev.before 9997 = 0 ∨ ev.before 9998 = 8 →
      Landing bs ev 0x251
  | pack1 : ev.command = 5 → ev.before 9997 ≠ 0 → ev.before 9998 = 1 → Landing bs ev 0x227
  | unpack1 : ev.command = 6 → ev.before 9997 ≠ 0 → ev.before 9998 = 1 → Landing bs ev 0x232
  | pack4 : ev.command = 5 → ev.before 9997 ≠ 0 → ev.before 9998 = 4 → Landing bs ev 0x247
  | unpack4 : ev.command = 6 → ev.before 9997 ≠ 0 → ev.before 9998 = 4 → Landing bs ev 0x24d
  | invoke {b pre code} : decode bs = some b → Embedded bs b pre ⟨ev.command,code⟩ →
      Landing bs ev 0x348

variable {bs : Bytes} {ev : Event} {exit : Nat}

theorem Command.landing (cmd : Command ev) {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) : ∃ pc, Landing bs ev pc := by
  obtain ⟨lo,hi,width⟩ := cmd
  by_cases nested : 7 ≤ ev.command
  · obtain ⟨b,_,file⟩ := verify_iff.mp ok
    have inside : ev.command ∈ b.modules.map Module.slot := by
      rw [(verified_slots ok file).1, List.mem_range']
      exact ⟨ev.command-7,by omega,by omega⟩
    obtain ⟨⟨id,code⟩,mem,eq⟩ := List.mem_map.mp inside
    change id = ev.command at eq
    subst id
    obtain ⟨_,_,order⟩ := List.append_of_mem mem
    exact ⟨_,.invoke file (embedded file order)⟩
  by_cases reset : ev.command = 1
  · exact ⟨_,.reset reset⟩
  by_cases log : ev.command = 2 ∨ ev.command = 3
  · exact ⟨_,.log log⟩
  by_cases sys : ev.command = 4
  · exact ⟨_,.system sys⟩
  have move : ev.command = 5 ∨ ev.command = 6 := by omega
  by_cases zero : ev.before 9997 = 0
  · exact ⟨_,.done move (.inl zero)⟩
  rcases width move zero with one | four | eight
  · rcases move with pack | unpack
    · exact ⟨_,.pack1 pack zero one⟩
    · exact ⟨_,.unpack1 unpack zero one⟩
  · rcases move with pack | unpack
    · exact ⟨_,.pack4 pack zero four⟩
    · exact ⟨_,.unpack4 unpack zero four⟩
  · exact ⟨_,.done move (.inr eight)⟩

private def exits : List Nat := [0x2c8,0x2a8,0x2ef,0x251,0x227,0x232,0x247,0x24d,0x348]

private theorem pinned : exits.all (fun pc => decide (0x100 ≤ pc ∧ pc < 0x100 + 624 ∧
    slice (bytes launcher) (pc-0x100) 1 = [195])) = true := by decide +kernel

theorem Landing.block (land : Landing bs ev exit) {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) : Block bs exit [.ret] := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  have member : exit ∈ exits := by cases land <;> decide
  obtain ⟨lo,hi,pin⟩ := of_decide_eq_true (List.all_eq_true.mp pinned _ member)
  rw [← (sections file).launcher,slice_slice _ _ _ _ _ (by omega),Nat.add_sub_of_le lo] at pin
  exact Block.of_slice pin ⟨[],rfl⟩

end FormLang.Stage2.HostPort
