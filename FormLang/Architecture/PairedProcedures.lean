import FormLang.Architecture.BootDispatch
import FormLang.Backend.X64Dispatch
import FormLang.Backend.X64Invoke
import FormLang.Backend.X64ResetBytes
import FormLang.Sys.KAdmissionX64

/-! Typed registry of the nine generated paired SERVICE procedures. Every
member has a source specification, proof about the actual generator, ABI
lowering and position. Handwritten assembly remains separately checked. -/
namespace FormLang.Architecture.PairedProcedures
open Isa Sys Backend.X64

inductive Role where
  | dispatch | invoke | reset
  | account (lane : Bool) (op : KAdmission.Op)
  deriving DecidableEq

def roles : List Role := [.dispatch,.invoke,.reset,.account false .dispatch,.account true .dispatch,
  .account false .finish,.account false .reserve,.account true .finish,.account true .reserve]

def offset : Role → Nat
  | .dispatch => 0x1640
  | .invoke => 0x19050
  | .reset => 0x1cb0
  | .account false .dispatch => 0x1690
  | .account true .dispatch => 0x19a0
  | .account false .finish => 0x18000
  | .account false .reserve => 0x18310
  | .account true .finish => 0x18620
  | .account true .reserve => 0x18930

theorem complete (r : Role) : r ∈ roles := by
  cases r with
  | account lane op => cases lane <;> cases op <;> decide
  | _ => decide

theorem unique : (roles.map offset).Nodup ∧ roles.length = 9 := by decide

def tenant (i : Bool) : KAdmission.Tenant := if i then ⟨1,by decide⟩ else ⟨0,by decide⟩

def source : Role → Sys Unit
  | .dispatch => BootDispatch.dispatch
  | .invoke => KGuest.guest
  | .reset => KScrub.scrub
  | .account i op => do let _ ← KAdmission.transition (tenant i) false op; pure ()

def requires : Role → MSt → Prop
  | .dispatch => BootDispatch.separated
  | .invoke => fun s => s.regs 0 < 256
  | .reset => fun _ => True
  | .account .. => fun s => KAdmission.Valid s.mem

def ensures : Role → MSt → MSt → Cost Res → Prop
  | .dispatch => fun s u c => BootDispatch.footprint s u ∧
      c = BootDispatch.price BootDispatch.selected (decide (s.mem (s.regs 1) = 0))
  | .invoke => KGuest.Contract
  | .reset => fun s u c => KScrub.Cleared s u (s.regs 1) ∧ KScrub.Preserved s u ∧
      c = KScrub.scrubCost (s.regs 1)
  | .account i op => fun s u _ => KAdmission.Result (tenant i) false op s u ∧
      KAdmission.Valid u.mem ∧ KAdmission.Frame (tenant i) false s.mem u.mem

def safe : Role → MSt → Prop
  | .account .. => fun s => KAdmission.Valid s.mem
  | .dispatch => BootDispatch.separated
  | .invoke => fun _ => True
  | .reset => fun _ => True

def spec (r : Role) : Spec MSt Unit where
  init := requires r
  safe := safe r
  enabled s _ := requires r s
  next s _ u c := ensures r s u c ∧ safe r u
  initial s h := by cases r <;> first | exact h | trivial
  preserve _ _ _ _ _ _ h := h.2

theorem implements (r : Role) : Implements (spec r) id (fun _ => source r) := by
  intro s _ _ en
  change requires r s at en
  change ∃ u c, Eval (gen (source r)) s u c ∧ ensures r s u c ∧ safe r u
  cases r with
  | invoke =>
    obtain ⟨u,c,run,post⟩ := KGuest.guest_correct s en
    exact ⟨u,c,run,post,trivial⟩
  | reset =>
    obtain ⟨u,run,cleared,regs⟩ := KScrub.scrub_spec s
    exact ⟨u,_,run,⟨cleared,regs,rfl⟩,trivial⟩
  | account i op =>
    obtain ⟨u,c,run,_⟩ := KAdmission.transition_spec (tenant i) false op s
    have post := KAdmission.machine_safe (t := tenant i) (b := false) (op := op) (s := s)
      en (sys_correct _ run)
    exact ⟨u,c,run,post,post.2.1⟩
  | dispatch =>
    let empty := decide (s.mem (s.regs 1) = 0)
    have enabled : BootDispatch.spec.enabled s empty := by simp [BootDispatch.spec,empty]
    obtain ⟨u,run⟩ := BootDispatch.family.exactCost BootDispatch.selected s empty en enabled
    have post := (BootDispatch.family.build BootDispatch.selected).checked.refines
      (s := s) (a := empty) (t := u) en enabled (sys_correct _ run)
    exact ⟨u,_,run,⟨post.1.1,rfl⟩,post.2⟩

def certified (r : Role) : Certified (spec r) id := ⟨fun _ => source r,implements r⟩

def code (r : Role) := compile (gen ((certified r).program ()))

/-- Explicit ABI choice. `invoke` returns two registers and the accounting
functions take the arena pointer in the third argument. -/
def emit (r : Role) : Except String ByteArray := do
  match r with
  | .dispatch | .reset => encodeAll (← fnCode (code r) 0)
  | .invoke =>
    let body ← lowerA (code r) (Invoke.suffix ++ [.ret])
    encodeAll (pro 0 ++ body)
  | .account .. =>
    let body ← lowerA (code r) (epi ++ [.ret])
    encodeAll (saved.map XInstr.push ++ [.movR GP 2] ++ body)

/-- Independent pins and specialized production encoders used for admission. -/
def expected : Role → Except String ByteArray
  | .dispatch => .ok ⟨Dispatch.expected.toArray⟩
  | .invoke => .ok ⟨Invoke.expected.toArray⟩
  | .reset => encodeAll Scrub.reset
  | .account i op => KAdmission.admissionBytes (tenant i) false op

private theorem encode_known {xs : Except String (List XInstr)} {body : List XInstr}
    {text : List UInt8} (h : xs = .ok body)
    (bytes : encFrom (pro 0 ++ body) 0 (pro 0 ++ body) = .ok text) :
    (xs >>= fun code => encodeAll (pro 0 ++ code)) = .ok ⟨text.toArray⟩ := by
  rw [h]
  change encodeAll (pro 0 ++ body) = _
  unfold encodeAll; rw [bytes]; rfl

theorem exact_bytes (r : Role) : emit r = expected r := by
  cases r with
  | dispatch =>
    change (fnCode Dispatch.code 0 >>= encodeAll) = _
    rw [Dispatch.native_lowers]; rfl
  | reset =>
    change (fnCode Scrub.code 0 >>= encodeAll) = _
    rw [Scrub.native_lowers]; rfl
  | invoke => exact encode_known (xs := Invoke.lowered) Invoke.lower_ok Invoke.encoded
  | account i op => rfl

/-- No row is just a byte comparison. Existence rules out a vacuous
contract for nonterminating code, and determinism covers every completed run. -/
theorem contract (r : Role) (s : MSt) (h : requires r s) :
    (∃ u c, Steps (code r) 0 s (code r).length u c) ∧
    ∀ u c, Steps (code r) 0 s (code r).length u c → ensures r s u c ∧ safe r u := by
  have inv := (spec r).initial s h
  exact ⟨(certified r).checked.total s () inv h,fun u c path =>
    ((certified r).checked.refines (s := s) (a := ()) (t := u) inv h path).1⟩

end FormLang.Architecture.PairedProcedures
