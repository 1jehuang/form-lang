import FormLang.Sys.Tso

/-!
# M4.6: run `python3 scripts/tso-herd.py` from the checkout

`mem_outcomes` relates the enumerator to actual Tso.Reach, not to herd.
The differential result is observed, trusting Lean execution, the independent
hand transcription in the Python driver, its state parser and herd7's X86
frontend and installed x86tso.cat (tested with 7.56+03). This is a local
litmus suite, not all upstream tests or a proof of model equivalence.

Assume straight-line, fault-free code, distinct aligned WB words x,y initially
zero, empty buffers, no outside agents, no mixed sizes. Tso.init uses word
indices 0,1, register 3 = 1. herd uses symbolic addresses and immediate 1
(or EBX initially 1 for XCHG). Values fit 32 bits, no flags consumed.
Compare sets, not frequencies, of drained final x,y and all load/RMW result
registers (4 = EAX, 5 = ECX, 6 = EBX). XCHG consumes EBX in place, while
Lean writes a fresh destination and never reuses its source. Basic.fence is
assumed to lower to MFENCE. No fairness, compiler or hardware validation.
The locked extension uses X86_64 and x86tso-mixed.cat, with 64-bit words.
CMPXCHG uses herd's memory-first syntax and returns the old value via RAX.
Compare sbC, two contenders and failed CAS after a buffered store (expected
0 vs 1). XADD is an event projection, NOT frontend opcode coverage: herd
7.56+03 rejects xaddq. LOCK ADD has the same locked read/add/write memory
footprint. Recover the dead-after-use XADD result from the read of each
CAT rmw edge, not a separate load. This assumes identical memory semantics,
no overflow and no later use of the changed register or flags. Compare incr2
and a store-buffering variant. The locked probes end in old values in CPU
order, preceded by RCX loads if present. The contended tests abstract the
RMWs in boottime.rs handoff (timestamp specialized to 1) and mark (index),
not their callers or the subsequent publication of timestamps. The separate
source check (`python3 scripts/check-tso-boottime.py ../rust-kernel`) compiles
that module with stand-ins for clocks and logging, not a linked kernel.

Separate diagnostic, not an agreement case: for two CAS(1,1) on x=0,
herd 7.56+03 x86tso-mixed.cat admits a circular execution where each
reads the other's write of 1. The Lean result below rules this out. The
driver reports the raw discrepancy and also checks that adding acyclicity
of rf | rmw for this diagnostic eliminates it. No extra constraint is
applied to any differential case.
-/

namespace FormLang.Sys.Tso.Herd

abbrev Probe := List (Nat × Nat)

def observe (rs : Probe) (d : Cfg) : List Nat :=
  d.mem X :: d.mem Y :: rs.map (fun (i, k) => reg d i k)

def outcomes (c : Cfg) (rs : Probe) : List (List Nat) :=
  (((reachList (measure c) c).filter (fun d => decide (Final d))).map (observe rs)).eraseDups

theorem mem_outcomes {c : Cfg} {rs : Probe} {v : List Nat} :
    v ∈ outcomes c rs ↔ ∃ d, Reach c d ∧ Final d ∧ observe rs d = v := by
  simp only [outcomes, List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨h, hf⟩, hv⟩
    exact ⟨d, reach_of_mem h, hf, hv⟩
  · rintro ⟨d, h, hf, hv⟩
    exact ⟨d, ⟨reach_mem_reachList h _ (Nat.le_refl _), hf⟩, hv⟩

example : ∀ d, Reach (init [[.cmpxchg 4 1 3 3], [.cmpxchg 4 1 3 3]]) d → Final d →
    observe [(0, 4), (1, 4)] d = [0, 0, 0, 0] :=
  forall_final_of_check _ _ (by decide +kernel)

def suite : List (String × Cfg × Probe) :=
  let pair := [(0, 4), (1, 4)]
  [("SB", sb [] [], pair),
   ("OneFence", sb [.mfence] [], pair),
   ("TwoFences", sb [.mfence] [.mfence], pair),
   ("SysFence", sb [.basic .fence] [.basic .fence], pair),
   ("Exchange", sbX, pair ++ [(0, 6), (1, 6)]),
   ("CasSB", sbC, pair ++ [(0, 6), (1, 6)]),
   ("CasRace", init [[.cmpxchg 4 1 7 3], [.cmpxchg 4 1 7 3]], pair),
   ("CasFailSB", init [[stX, .cmpxchg 6 1 7 3, ldY 4], [stY, .cmpxchg 6 2 7 3, ldX 4]],
     pair ++ [(0, 6), (1, 6)]),
   ("XaddRace", incr2, pair),
   ("XaddSB", init [[.xadd 6 1 3, ldY 4], [.xadd 6 2 3, ldX 4]],
     pair ++ [(0, 6), (1, 6)]),
   ("MP", mp, [(1, 4), (1, 5)]),
   ("LB", lb, pair),
   ("IRIW", iriw, [(2, 4), (2, 5), (3, 4), (3, 5)]),
   ("PlainInc", incr2Plain, pair),
   ("Forward", init [[stX, ldX 4, ldY 5], [stY, ldY 4, ldX 5]],
     [(0, 4), (0, 5), (1, 4), (1, 5)])]

end FormLang.Sys.Tso.Herd

open FormLang.Sys.Tso.Herd in
def main : IO Unit := do
  for (name, c, rs) in suite do
    IO.println s!"{name} {outcomes c rs}"
