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
No locked CMPXCHG or XADD comparison: the tested X86 frontend rejects
these locked forms. Do not substitute unlocked instructions for them.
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

def suite : List (String × Cfg × Probe) :=
  let pair := [(0, 4), (1, 4)]
  [("SB", sb [] [], pair),
   ("OneFence", sb [.mfence] [], pair),
   ("TwoFences", sb [.mfence] [.mfence], pair),
   ("SysFence", sb [.basic .fence] [.basic .fence], pair),
   ("Exchange", sbX, pair ++ [(0, 6), (1, 6)]),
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
