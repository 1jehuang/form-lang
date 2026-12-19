import FormLang.Machine.Ports
import Std.Data.HashSet.Lemmas

namespace FormLang.Machine.ReturnIface
open Proc Ports

private def capturePC (s : Site) : Option Nat := match s.stmt with
  | .capture _ => some s.pc
  | _ => none

def accept (k : Kernel.Image) : Bool :=
  let captures := Std.HashSet.ofList (k.sites.filterMap capturePC)
  let ops := Primitives.ops k.raw
  k.sites.all fun s => match s.stmt with
    | .call p _ => !captures.contains s.fall || ops.all fun o => o.pc k.raw != p || returns o
    | _ => true

theorem captured {k : Kernel.Image} (ok : accept k = true) {s c : Site}
    (ms : s ∈ k.sites) (mc : c ∈ k.sites) {o : Primitives.Op} (mo : o ∈ Primitives.ops k.raw)
    {args dst} (call : s.stmt = .call (o.pc k.raw) args) (next : c.pc = s.fall)
    (cap : c.stmt = .capture dst) : returns o = true := by
  have mem : s.fall ∈ k.sites.filterMap capturePC :=
    List.mem_filterMap.mpr ⟨c, mc, by simp [capturePC, cap, next]⟩
  unfold accept at ok
  have h := List.all_eq_true.mp ok s ms
  simp [call, mem] at h
  simpa using h o mo

variable {b : Bank} {i : Input} {t : CPU} {o : Primitives.Op}

theorem action_spec : match (eval b i t o).action with
    | .ret x => x.isSome = returns o
    | .enter a => o = .enter ∧ a = t.r .di
    | .idle => o = .control .idle
    | .stop => o = .halt ∨ o = .control .writeBase ∨ o = .control .join := by
  cases o with
  | control a => cases a <;> simp [eval, Ports.control, returns]
  | memory h => cases h <;> rfl
  | _ => simp [eval, returns]

theorem ret_spec {x} (h : (eval b i t o).action = .ret x) : x.isSome = returns o := by
  simpa only [h] using action_spec (b := b) (i := i) (t := t) (o := o)

theorem idle_spec (h : (eval b i t o).action = .idle) : o = .control .idle := by
  simpa only [h] using action_spec (b := b) (i := i) (t := t) (o := o)

theorem enter_spec {a} (h : (eval b i t o).action = .enter a) : o = .enter ∧ a = t.r .di := by
  simpa only [h] using action_spec (b := b) (i := i) (t := t) (o := o)

theorem stop_spec (h : (eval b i t o).action = .stop) :
    o = .halt ∨ o = .control .writeBase ∨ o = .control .join := by
  simpa only [h] using action_spec (b := b) (i := i) (t := t) (o := o)

end FormLang.Machine.ReturnIface
