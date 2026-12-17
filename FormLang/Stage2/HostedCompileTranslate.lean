import FormLang.Stage2.HostedCompileNativeInput
import FormLang.Stage2.HostedCompileAssemble
import FormLang.Stage2.HostedCompileRaw

/-!
# Fetched responses to the actual assembly and Sys dispatches

No reply parameter, independent bound on plan words, absence of embedded
NULs in the assembly, or assumption of successful Sys compilation. The
assembler decision is on the visible prefix. The Sys caller below gets
a nonempty byte string, as checked by its two possible predecessors.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)
open LinuxSeed (verify)
open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}

theorem Locals.append (left : Locals seed es) (right : Locals seed fs) : Locals seed (es ++ fs) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (left e) (right e)

theorem Locals.pair {slot : Nat} (reset : HostedProof.Reset r) (dispatch : Dispatch slot m g d)
    (run : Returned seed slot m g) (lo : 7 ≤ slot := by decide) (hi : slot < 20 := by decide) :
    Locals seed [r,d] := by
  intro e hit
  rcases List.mem_cons.mp hit with rfl | rest
  · exact .reset reset
  cases List.mem_singleton.mp rest
  exact run.served dispatch lo hi

def Text (cs : List Nat) := ∀ c ∈ cs, 0 < c ∧ c ≤ 255

theorem Text.visible (h : Text cs) : RegisterGuest.visible cs = cs :=
  visible_all fun c hit => Nat.ne_of_gt (h c hit).1

theorem Text.fits (h : Text cs) : ∀ c ∈ cs, c < 2^32 := fun c hit =>
  Nat.lt_of_le_of_lt (h c hit).2 (by decide)

theorem Text.encoded (fit : (sysA code).length ≤ 131072) : Text (sysA code) := by
  obtain ⟨data,_,codes,framed⟩ := NamedScalar.framed fit
  unfold Artifact.input at framed
  split at framed
  · rename_i valid
    rw [← codes]
    intro c h
    obtain ⟨b,hit,rfl⟩ := List.mem_map.mp h
    have nz : b.toNat ≠ 0 := fun eq => valid.2.2 ((UInt8.toNat_inj.mp eq : b = 0) ▸ hit)
    have lt := b.toNat_lt
    omega
  contradiction

/-- Read the successful lengths and slices from the actual RET state. -/
theorem Assemble.accept (ok : verify seed = true) (pre : Input s xs)
    (fits : ∀ c ∈ xs, c < 2^64) (src : Produced (visible xs) ws code) :
    ∃ t es, Run B.language s B.raw t es ∧ Locals seed es ∧ es.map HostPort.Event.command = [1,8] ∧
      Ready s t ws (sysA code) ∧ Text (sysA code) := by
  have input := source_input pre.bound fits
  obtain ⟨_,native⟩ := src.verified ok (ProofDriver.Budget.entry _) (RegisterGuest.visible_input input)
  obtain ⟨_,call,_⟩ := native.fetched
  obtain ⟨_,_,_,_,addr,_,_,steps,_⟩ := call.execution
  have ran := Returned.sparse (source_fits fits) addr steps
  have text := Text.encoded native.result.fit
  obtain ⟨_,r,d,path,reset,dispatch,ready⟩ := success pre native.read native.result.room native.result.fit text
  exact ⟨_,_,path,Locals.pair reset dispatch ran,by simp [reset.command,dispatch.command],ready,text⟩

/-- In particular the compiler is not reached on a late vector failure
with a nonzero plan prefix but an unpublished total. -/
theorem Assemble.reject_framed (ok : verify seed = true) (pre : Input s xs)
    (fits : ∀ c ∈ xs, c < 2^64) (bad : translation (visible xs) = none) :
    ∃ t es, Run B.language s B.halt t es ∧ Locals seed es ∧ es.map HostPort.Event.command = [1,8] ∧
      t.mem 75 = 35 ∧ ∀ i, i < 16777216 → i ≠ 75 → i ≠ 9999 → t.mem i = s.mem i := by
  obtain ⟨g,ran,report⟩ := decision ok pre.bound fits
  have zeroed := report.total
  rw [bad] at zeroed
  change g 524287 = 0 at zeroed
  obtain ⟨_,_,path,reset,dispatch⟩ := run pre g
  rw [result,ite_eq_left zeroed] at path
  refine ⟨_,_,path,Locals.pair reset dispatch ran,by simp [reset.command,dispatch.command],rfl,?_⟩
  intro i lo off port
  exact (show (withTotal (returned s xs g) g).mem i = (returned s xs g).mem i from
    ite_eq_right off).trans (returned_low s xs g lo port)

theorem Assemble.reject (ok : verify seed = true) (pre : Input s xs)
    (fits : ∀ c ∈ xs, c < 2^64) (bad : translation (visible xs) = none) :
    ∃ t es, Run B.language s B.halt t es ∧ Locals seed es ∧ es.map HostPort.Event.command = [1,8] ∧
      t.mem 75 = 35 := by
  obtain ⟨_,_,path,calls,order,status,_⟩ := reject_framed ok pre fits bad
  exact ⟨_,_,path,calls,order,status⟩

theorem Raw.run (ok : verify seed = true) (pre : Input s cs) (text : Text cs) (localSeed : s.mem 131 = 0) :
    ∃ g es, Run B.raw s B.compiled (returned s cs g) es ∧ Locals seed es ∧
      es.map HostPort.Event.command = [1,7] ∧ NativeBootstrap.Compilation cs g := by
  obtain ⟨g,ran,report⟩ := decision ok pre.bound text.fits
  rw [text.visible] at report
  obtain ⟨_,_,path,reset,dispatch⟩ := internal pre localSeed g
  exact ⟨g,_,path,Locals.pair reset dispatch ran,by simp [reset.command,dispatch.command],report⟩

end FormLang.Stage2.HostedCompile
