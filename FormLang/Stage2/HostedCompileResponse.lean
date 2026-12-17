import FormLang.Stage2.HostedCompileResolve

/-!
# The real slot 9 return branches of the compiler

The status and count come from two loads in the mapped window. An
unrecognised error leaves the old diagnostic (26) alone. The other
errors set it to 21 plus the status, not to the status itself.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofDriver
open LinuxExec.Staging (window)
open LinuxExec (view)
open LinuxSeed (guestWords)
open ProofImports (File Snapshot)
open ProofInbox (cursor records)

variable {files : List File} {xs : List Nat} {a : Nat} {m g : RAM} {s : St}

namespace Resolve
open HostedProof (reply Reset Guest Dispatch guest_reply reply_low)
open Assemble (counter)

variable {i : Nat} {t : St}

variable {code count : Nat}

theorem map_span (h : Guest m g) (data : At g a xs) (room : a + xs.length ≤ 16777216) :
    At m (16777216 + a) xs := by
  intro j hj
  rw [Nat.add_assoc,h (a+j) (by omega)]
  exact data j hj

def readback (s : St) (code count : Nat) := setReg (setReg s R.code code) R.w count

def branch : Code :=
  .branch ⟨.reg R.code, .eq, .lit 0⟩ Label.resolved.bytes ::
  .branch ⟨.reg R.code, .eq, .lit 1⟩ Label.requests.bytes ::
  .branch ⟨.reg R.code, .gt, .lit 4⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 21) .add (.reg R.code))) ::
  .jump Label.halt.bytes :: .label Label.requests.bytes :: B.requests

theorem load (base : s.regs R.base = 17301504) (h : Guest s.mem g)
    (status : g 524286 = code) (size : g 524287 = count) :
    Run B.after_128 s branch (readback s code count) [] := by
  have x : s.mem (s.regs R.base - 2) = code := by rw [base]; exact (h _ (by decide)).trans status
  have y : s.mem (s.regs R.base - 1) = count := by rw [base]; exact (h _ (by decide)).trans size
  rw [←x,←y]
  have a : s.regs R.base - 2 < 33554432 := by omega
  have b : s.regs R.base - 1 < 33554432 := by omega
  exact Run.assign ⟨⟨trivial,trivial⟩,a⟩ (Run.assign ⟨⟨trivial,trivial⟩,b⟩ Run.refl)

theorem success (yes : s.regs R.code = 0) : Run branch s B.resolved s [] :=
  Run.yes (l := .resolved) (decide_eq_true yes) trivial trivial Run.refl

theorem retry (ask : s.regs R.code = 1) : Run branch s B.requests s [] :=
  Run.no (decide_eq_false (show s.regs R.code ≠ 0 by omega)) trivial trivial
    (Run.yes (l := .requests) (decide_eq_true ask) trivial trivial Run.refl)

def failure (s : St) := if s.regs R.code > 4 then s else store s 75 (21+s.regs R.code)

theorem failed (bad : 2 ≤ s.regs R.code) : Run branch s B.halt (failure s) [] := by
  refine Run.no (decide_eq_false (show s.regs R.code ≠ 0 by omega)) trivial trivial
    (Run.no (decide_eq_false (show s.regs R.code ≠ 1 by omega)) trivial trivial ?_)
  unfold failure
  split
  · rename_i high
    exact Run.yes (l := .halt) (decide_eq_true high) trivial trivial Run.refl
  rename_i small
  exact Run.no (decide_eq_false small) trivial trivial (Run.slot (Run.jump (l := .halt) Run.refl)
    (safe := ⟨trivial,trivial,show 21 + s.regs R.code < 2^64 by omega⟩))

def asking (s : St) := setReg (setReg s R.start (s.regs R.serial)) R.last (s.regs R.serial + s.regs R.w)

theorem begin_batch (kind : s.regs R.kind = 1) (serial : s.regs R.serial = 17825792)
    (budget : s.regs R.budget = 786432) (pos : 0 < s.regs R.w) (bound : s.regs R.w ≤ 786432) :
    Run B.requests s B.request (asking s) [] := by
  have skip : s.regs R.kind ≠ 5 := by omega
  have enough : ¬ s.regs R.w > s.regs R.budget := by omega
  have safe : s.regs R.serial + s.regs R.w < 2^64 := by omega
  refine Run.no (decide_eq_false skip) trivial trivial (Run.no (decide_eq_false (Nat.ne_of_gt pos))
    trivial trivial (Run.no (decide_eq_false enough) trivial trivial ?_))
  exact Run.assign trivial (Run.assign ⟨trivial,trivial,safe⟩ (Run.label Run.refl))

end Resolve
end FormLang.Stage2.HostedCompile
