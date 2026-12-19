import FormLang.Stage2.LinuxExecSeed
import FormLang.Stage2.HostPortRealized

/-!
# All generated x86-64 bodies in the verified Linux image

The stage selects the texts, not just their paths. In particular we never
transfer the cold driver's control-flow theorem to the live driver. We use
the actual loaded address of each slot; the no-port and service-enabled
translations have different semantics at stores. The launcher's external
service contract is not a proof that Linux returns or honors a request.
-/
namespace FormLang.Machine.LiveHost
open Stage2 LinuxSeed
open Artifact (Bytes)
open HostPort

variable {stage : Stage} {bs : Bytes} {id start : Nat}

/-- Every dynamically dispatched module, not just the two file/proof
modules for which the checkout contains bespoke source proofs. -/
private theorem named {src : Source} (mem : src ∈ stage.sources) (host : 20 ≤ src.slot) :
    src.named = true := by
  have all : stage.sources.all (fun s => decide (s.slot < 20) || s.named) = true := by
    cases stage <;> rfl
  have h := List.all_eq_true.mp all src mem
  simpa [Nat.not_lt_of_le host] using h

/-- The read/write/ADD guards refer to the named Form program, not to
executions of generated code. A chronological contract gives an abstract
caller trace; substituting a provider executes the tail from its actual
reply state, which need not be the one chosen by the abstract trace. -/
def Returns (bs : Bytes) (start : Nat) (p : NamedControl.Program) : Prop :=
  ∀ {w : Window} {x : LinuxExec.State} {h : Nat → Nat} {es : List Event}
    {service : Service} {out : NamedScalar.State p.names.length},
    Stack w → Entry w x → Mapped w x.mem h →
    SafePath p.body p.body ⟨(NamedScalar.view p.names.length (view w x)).regs,h⟩ [] out es →
    HostPort.Contract service es →
    (∃ y, Steps bs w service [] start x LinuxExec.returnIP y es ∧ Returned w x out y) ∧
    ∀ {body : Implementation}, Provides bs w body [] es →
      ∃ y, Realized bs w service body [] start x LinuxExec.returnIP y es ∧ Returned w x out y

theorem returns {p : NamedControl.Program} {src : NamedParse.Bytes}
    (admit : NamedControl.Admitted src p) (g : Installed bs id start p.code stage) :
    Returns bs start p := by
  intro w x h es service out stack entry ram path contract
  let s := {view w x with mem := h}
  have rel : Rel w x s x := ⟨entry,fun _ _ => rfl,ram,fun _ _ => rfl,fun _ _ => rfl⟩
  change SafePath p.body p.body (NamedScalar.view p.names.length s) [] out es at path
  have homes := admit.valid.homes
  obtain ⟨t,trace,result⟩ := path.lower admit.lowered (rel.fits homes) contract.replies
  exact ⟨g.finish stack entry rel trace contract homes result,fun provide =>
    g.return_realized stack entry rel trace contract provide homes result⟩

/-- Derive the program, the code, the entry address, all row witnesses
and execution through RET directly from the ELF admission result. -/
theorem host (ok : stage.verify bs = true) (lo : 20 ≤ id) (hi : id < 64) :
    ∃ src ∈ stage.sources, ∃ p : NamedControl.Program, ∃ start, src.slot = id ∧
      NamedControl.Admitted src.raw p ∧ extract bs id = some p.code ∧
      address bs id = some (imageBase + start) ∧ Installed bs id start p.code stage ∧
      Returns bs start p := by
  obtain ⟨b,_,file⟩ := verify_iff.mp ok
  have mem : id ∈ b.modules.map Module.slot := by
    rw [(verified_slots ok file).1, List.mem_range']
    exact ⟨id-7,by omega,by omega⟩
  obtain ⟨⟨k,code⟩,inside,atSlot⟩ := List.mem_map.mp mem
  change k = id at atSlot
  subst k
  have get := (extract_exact file).mpr inside
  obtain ⟨src,listed,slot,spec⟩ := (verified_extract ok).mp get
  change id = src.slot at slot
  rw [ite_eq_left (named listed (slot ▸ lo))] at spec
  obtain ⟨p,admit,eq⟩ := spec
  change code = p.code at eq
  subst code
  obtain ⟨start,g⟩ := installed_at ok lo get
  exact ⟨src,listed,p,start,slot.symm,admit,get,g.address,g,returns admit g⟩

/-- Selection partition for the *installed* image. No code or addresses
are supplied. Every guest fuel, and every returning named path respecting
its service contract, use bytes from that same file. -/
theorem execute (ok : Live.verify bs = true) (lo : 7 ≤ id) (hi : id < 64) :
    ∃ src ∈ Live.sources, ∃ code start, src.Produces ⟨id,code⟩ ∧ extract bs id = some code ∧
      address bs id = some (imageBase+start) ∧
      (if id < 20 then LinuxExec.Guest bs id start code ∧
        ∀ {w x}, LinuxExec.Entry w x → ∀ fuel,
          (LinuxExec.run code fuel 0 (LinuxExec.view w x)).Realized bs w x start start x
       else Installed bs id start code .live ∧
         ∃ p, NamedControl.Admitted src.raw p ∧ code = p.code ∧ Returns bs start p) := by
  by_cases h : id < 20
  · simp only [ite_eq_left h]
    exact LinuxExec.verified_execute_at (stage := .live) ok lo h
  · simp only [ite_eq_right h]
    obtain ⟨src,listed,p,start,slot,admit,get,addr,g,ret⟩ := host (stage := .live) ok (by omega : 20 ≤ id) hi
    have kind := named (stage := .live) listed (by omega)
    have made : src.Produces ⟨id,p.code⟩ := ⟨slot.symm,by rw [ite_eq_left kind]; exact ⟨p,admit,rfl⟩⟩
    exact ⟨src,listed,p.code,start,made,get,addr,g,p,admit,rfl,ret⟩

end FormLang.Machine.LiveHost
