import FormLang.Stage2.ProofMeasured
import FormLang.Stage2.ProofClaims

/-! One source acquisition, two compiler executions, no supplied ELF or
proof success. The same pre-open gate decides the complete measured option
on both returns. The file observation uses the Linux data buffer, not an
independently staged ideal file. For an installed file the two quotation
snapshots coincide even if the unobserved RAM and scratch are different.
These statements do not execute the host glue between commands. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofInbox ProofSource NativeTrapRun NativeBootstrap
open LinuxExec (State Window)
open HostFile (Request)
open Backend.X64 (XSt)

universe u
variable {seed bs : Bytes} {e : Metadata.Inputs} {world : ProofInbox.Directory}
  {files : Files} {cs : List Nat} {hw : World} {counter : Nat} {w : Window} {x y : State}
  {cells : Nat → Nat} {t : Transcript} {r : Request} {d : HostFile.Directory}
  {g : Buffer} {next : XSt → LinuxMetadata.Cursor} {p : LinuxMetadata.Plan}
  {o : HostFile.Write} {we pe : Option (Fin 4095)}

structure Linked (seed : Bytes) (e : Metadata.Inputs) (world : ProofInbox.Directory)
    (files : Files) (cs : List Nat) (hw : World) (counter : Nat) (w : Window) (x y : State)
    (cells : Nat → Nat) : Prop where
  input : Acquired seed e world files cs
  linux : XResult seed (observations e.env) e.path files cs w x y
  rv : Machine seed hw counter cs cells
  compiled : Compilation cs cells
  agree : HostFile.candidate (LinuxExec.view w y).mem cs.length =
    NativeFileProtocol.extract cells cs.length
  service : ∀ t d r, attempt seed (observations e.env) e.path (LinuxExec.view w y).mem t d r =
    attempt seed (regular world) e.path cells t d r

theorem Acquired.link (a : Acquired seed e world files cs) (entry : LinuxExec.Entry w x)
    (counter : Nat) (reliable : Reliable hw) :
    ∃ y cells, Linked seed e world files cs hw counter w x y cells := by
  obtain ⟨y,ram,post,run,comp,_,eq,act⟩ := dual a.started entry counter reliable
  exact ⟨y,ram,a,post,run,comp,eq,fun t d r => (act t d r).trans ((a.agree t).2 ram d r)⟩

/-- Total scalar dispatch. The blocked alternative includes non-scalar
sources and is not a rejection by the separate vector or library path. -/
theorem linked_dispatch (honest : e.Honest world) (maps : ReadEnv.Mappings e.env e.path)
    (entry : LinuxExec.Entry w x) (counter : Nat) (reliable : Reliable hw) :
    Blocked seed e ∨ ∃ files cs y cells, Linked seed e world files cs hw counter w x y cells := by
  cases start : launch seed (observations e.env) e.path with
  | none => exact .inl (blocked start)
  | some job =>
    obtain ⟨files,cs⟩ := job
    exact .inr ⟨files,cs,(acquire honest maps start).link entry counter reliable⟩

namespace Linked
variable (h : Linked seed e world files cs hw counter w x y cells)
include h

theorem gate (t : Transcript) (r : Request) :
    measured files (LinuxExec.view w y).mem cs.length t r = measured files cells cs.length t r ∧
    ∀ bs, measured files (LinuxExec.view w y).mem cs.length t r = some bs ↔
      Allowed seed world e.path t r bs := by
  have eq := fun bs => h.input.measured (bs := bs) (t := t) (r := r) h.linux.machine.decision
  refine ⟨?_,eq⟩
  have iff := fun bs => (eq bs).trans (h.input.measured h.compiled).symm
  cases a : measured files (LinuxExec.view w y).mem cs.length t r with
  | none =>
    symm
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro b hit
    cases a.symm.trans ((iff b).mpr hit)
  | some b => exact ((iff b).mp a).symm

theorem stopped (no : measured files (LinuxExec.view w y).mem cs.length t r = none) :
    (∀ b, ¬Allowed seed world e.path t r b) ∧
    attempt seed (observations e.env) e.path (LinuxExec.view w y).mem t d r = (false,d) ∧
    attempt seed (regular world) e.path cells t d r = (false,d) := by
  have denied : ∀ b, ¬Allowed seed world e.path t r b := by
    intro b allowed
    cases no.symm.trans (((h.gate t r).2 b).mpr allowed)
  have reject : attempt seed (observations e.env) e.path (LinuxExec.view w y).mem t d r =
      (false,d) := by
    apply h.linux.effects.blocked
    intro b permit
    cases no.symm.trans ((measured_iff h.input.started h.linux.machine.decision).mpr permit)
  exact ⟨denied,reject,(h.service t d r).symm.trans reject⟩

/-- Both successful gate observations refer to one plan, one parser result,
one instruction stream and one reloaded ELF. No request result is assumed. -/
theorem images (allow : Allowed seed world e.path t r bs) :
    HostFile.candidate (LinuxExec.view w y).mem cs.length = some bs ∧
    NativeFileProtocol.extract cells cs.length = some bs ∧
    ∃ plan ast xs, ScalarImage.{u} files cs t bs (LinuxExec.view w y).mem plan ast xs ∧
      ScalarImage.{u} files cs t bs cells plan ast xs ∧
      view plan (LinuxExec.view w y).mem = view plan cells := by
  have ok := h.input.receiptAny.mp allow.1
  obtain ⟨plan,ast,xs,v,build⟩ := receipt_build h.input.started ok
  have a := v.image.{u} h.linux.machine.decision
  have b := v.image.{u} h.compiled
  have c := HostFile.candidate_exact.mpr a.commit.valid
  exact ⟨c,h.agree.symm.trans c,plan,ast,xs,a,b,a.measured.trans b.measured.symm⟩

/-- Quantify over the actual lookup result, not the bytes used as the
precondition of the packing step. This also fixes every other independent
receipt for the same stable closure, even with a different transcript. -/
theorem consumed {out : Bool × HostFile.Directory} {ok : Bool}
    (allow : Allowed seed world e.path t r bs) (result : Published p bs d r o out ok)
    (yes : out.1 = true) :
    ∃ file, out.2 r.name = some file ∧ o.stage.contents = file ∧ Renamed p ∧
      (∀ u other, receiptAny seed (regular world) e.path u other = true → other = file) ∧
      NativeFileProtocol.extract cells cs.length = some file ∧
      ∃ plan ast xs, ScalarImage.{u} files cs t file (LinuxExec.view w y).mem plan ast xs ∧
        ScalarImage.{u} files cs t file cells plan ast xs ∧
        view plan (LinuxExec.view w y).mem = view plan cells := by
  have passed := result.value.symm.trans yes
  obtain ⟨same,renamed⟩ := result.installed passed
  refine ⟨bs,result.entry.trans (ite_eq_left passed),same,renamed,?_,(h.images allow).2⟩
  exact fun _ _ other => (receiptAny_unique other allow.1).2

theorem serve (accept : measured files (LinuxExec.view w y).mem cs.length t r = some bs)
    (io : Service g seed (LinuxExec.view w y).mem bs next p d r o we pe) :
    Allowed seed world e.path t r bs ∧
      ∃ z atWrite ok, Publication seed (observations e.env) e.path (LinuxExec.view w y).mem
        t d r bs g next p o we pe z atWrite ok := by
  have allow := ((h.gate t r).2 bs).mp accept
  have permit := (measured_iff h.input.started h.linux.machine.decision).mp accept
  have cand := (h.images.{0} allow).1
  exact ⟨allow,h.linux.effects.serve permit cand io⟩

end Linked
end FormLang.Stage2.ProofGate
