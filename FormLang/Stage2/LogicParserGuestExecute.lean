import FormLang.Stage2.LogicParserGuestPublication

/-!
# Slot 12 in the verified seed: termination and both outcomes

The natural-number ISA executes the actual extracted module from arbitrary
registers, with only the bounded NUL-terminated input specified. There is
no `Fetched`, source parse, given trace, acceptance or checker premise.
The executable-image and finite-word safety obligations for an invocation
on a particular host are distinct from this ISA execution theorem.
-/
namespace FormLang.Stage2.LogicParserGuest
open Isa
open NamedScalar (view)
open SelfHost (At)
open ProofDriver ProofJobs

variable {bs : Artifact.Bytes} {text goal script : Cells} {s t : Isa.MSt} {h : RAM} {j : Job}

/-- Recover the result on any complete fetched trace, including a rejecting
one. The executable code need not have been identified by the caller. -/
theorem verified_report {code : List Instr} {mem base cost}
    (verified : LinuxSeed.verify bs = true) (get : LinuxSeed.extract bs 12 = some code)
    (path : StepsF (fetchW (loadImg mem base (assemble code)) base code.length)
      0 s code.length t cost)
    (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text) :
    Report text t.mem := by
  have run : Run B.entry (view 23 s) B.halt (view 23 t) := ⟨cost,verified_path verified get path⟩
  exact run.report data cap nz

/-- No reset hypothesis. Arbitrary stale status words and scratch cells are
allowed here. The status/length and exported frame are read from `t.mem`. -/
theorem verified_execute_packet (verified : LinuxSeed.verify bs = true)
    (data : At s.mem 524288 (text ++ [0])) (cap : text.length ≤ 262144) (nz : 0 ∉ text)
    (mem : Mem) (base : Nat) :
    LinuxSeed.extract bs 12 = some program.code ∧
      ∃ t c, StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
        0 s program.code.length t c ∧ Report text t.mem := by
  obtain ⟨adm,get⟩ := verified_code verified
  obtain ⟨u,⟨c,path⟩,out⟩ := execute (s := view 23 s) data cap nz
  have lower : NamedControl.lower B.entry = some program.code := adm.lowered
  obtain ⟨t,steps,eq⟩ := NamedControl.lower_correct lower path
  rw [← eq] at out
  exact ⟨get,t,c,StepsF.of_steps (fetchW_load mem base program.code) steps,out⟩

/-- The real slot and staged RAM of a logical job. Unlike the forward cut
at `B.begin_frame`, both alternatives here execute to the end of the code. -/
theorem verified_execute (verified : LinuxSeed.verify bs = true) (kind : j.kind = 4)
    (valid : j.valid (large (h 12012)) = true) (staged : s.mem = parserInput h j)
    (mem : Mem) (base : Nat) :
    LinuxSeed.extract bs 12 = some program.code ∧
      ∃ t c, StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
        0 s program.code.length t c ∧ Report j.text t.mem := by
  obtain ⟨cap,nz⟩ := packet_bounds kind valid
  exact verified_execute_packet verified (by rw [staged]; exact special_input.1 kind) cap nz mem base

/-- In particular a source rejection forces an executed, zero-length
rejection. The converse is not claimed: finite guest arenas can fill. -/
theorem verified_reject (verified : LinuxSeed.verify bs = true) (kind : j.kind = 4)
    (valid : j.valid (large (h 12012)) = true) (staged : s.mem = parserInput h j)
    (layout : j.text = goal ++ 10 :: script) (bad : LogicSource.parse goal script = none)
    (mem : Mem) (base : Nat) :
    LinuxSeed.extract bs (parser j.kind) = some program.code ∧
      ∃ t c, StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
        0 s program.code.length t c ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0 := by
  obtain ⟨get,t,c,steps,out⟩ := verified_execute verified kind valid staged mem base
  exact ⟨by rw [kind]; exact get,t,c,steps,out.invalid layout bad⟩

end FormLang.Stage2.LogicParserGuest
