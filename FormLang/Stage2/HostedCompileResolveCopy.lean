import FormLang.Stage2.HostedCompileLarge
import FormLang.Stage2.HostedCompileAssembleInput

/-!
# The actual snapshot copy to slot 9

The bottom-tested loop starts at 400000 and copies exactly up to free,
not through it. The addition in the destination expression is evaluated
before the subtraction. The argument to the reset is unrestricted.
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

structure Input (s : St) (files : List File) : Prop where
  snapshot : Snapshot true files
  data : At s.mem 400000 (records files)
  free : s.regs R.free = (cursor files).free
  base : s.regs R.base = 17301504
  bound : s.regs R.bound = 2497152
  kind : s.regs R.kind = 1
  mode : s.mem 12012 = 524288

def next (s : St) (i : Nat) := if i < s.regs R.free then B.snapshot else B.before_128

private theorem step (s : St) (m : RAM) (dst : s.regs R.dst = 19477216)
    (lo : 400000 ≤ i) (hi : i < 2497152) :
    Run B.snapshot (counter s m i) (next s (i+1))
      (counter s (Isa.upd m (19477216 + i - 400000) (m i)) (i+1)) [] := by
  have addr : s.regs R.dst + i - 400000 = 19477216 + i - 400000 := by rw [dst]
  have off : s.regs R.dst + i - 400000 ≠ 9999 := by omega
  have sum : s.regs R.dst + i < 2^64 := by omega
  have wr : s.regs R.dst + i - 400000 < 33554432 := by omega
  have rd : i < 33554432 := by omega
  have inc : i + 1 < 2^64 := by omega
  rw [← addr,← Assemble.bump]
  refine Run.store off ⟨⟨trivial,trivial,sum⟩,trivial⟩ ⟨trivial,rd⟩ wr (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  unfold next
  split
  · rename_i more
    exact Run.yes (l := .snapshot) (decide_eq_true more) trivial trivial Run.refl
  rename_i done
  exact Run.no (decide_eq_false done) trivial trivial Run.refl

private theorem suffix (s : St) (dst : s.regs R.dst = 19477216) (lo : 400000 ≤ i)
    (data : At m i xs) (stop : i + xs.length = s.regs R.free) (hi : s.regs R.free < 2497152) :
    Run (next s i) (counter s m i) B.before_128
      (counter s (write m (19477216+i-400000) xs) (s.regs R.free)) [] := by
  induction xs generalizing i m with
  | nil =>
    have eq : i = s.regs R.free := stop
    subst i
    rw [next,ite_eq_right (Nat.lt_irrefl _)]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    rw [next,ite_eq_left (show i < s.regs R.free by omega)]
    have first := step s m dst lo (by omega)
    rw [head] at first
    apply Run.silentThen first
    rw [write,show 19477216+i-400000+1 = 19477216+(i+1)-400000 by omega]
    exact ih (by omega) (At_upd_out tail (.inr (by omega))) (by omega)

theorem copy (snap : Snapshot true files) (s : St) (dst : s.regs R.dst = 19477216)
    (free : s.regs R.free = (cursor files).free) (data : At m 400000 (records files)) :
    Run B.snapshot (counter s m 400000) B.before_128
      (counter s (write m 19477216 (records files)) (s.regs R.free)) [] := by
  have more : 400000 < s.regs R.free := free.symm ▸ positive snap
  have path := suffix s dst (Nat.le_refl _) data free.symm (free.symm ▸ room snap)
  rw [next,ite_eq_left more] at path
  exact path

end Resolve
end FormLang.Stage2.HostedCompile
