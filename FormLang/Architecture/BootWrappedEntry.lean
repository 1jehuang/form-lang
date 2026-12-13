import FormLang.Architecture.BootWrapped
import FormLang.Architecture.BootNativeStop

/-! Low stack layout for the paired dispatcher. The supervisor stack grows
below the 22-word trap frame. CALL places the return word immediately below
that frame. We assume that boundary, not a proof of interrupt entry. -/
namespace FormLang.Architecture.BootWrapped
open Isa Concurrent BootPair BootNativeExecution Backend.X64 Backend.X64.Dispatch

def stack (i : Bool) := token i + 16384 - 22*8 - 8

private theorem stack_hit {s : X86.MSt} {i : Bool} {w : Bool}
    (hit : Low.Hit s (stack i) w) (k : Nat) (hk : k < 6) :
    Low.Hit s (stack i - 8*(k+1)) w := by
  obtain ⟨low,f,look,d,allowed,addr⟩ := hit
  have page : X86.vpn (stack i - 8*(k+1)) = X86.vpn (stack i) := by
    have all : ∀ i : Bool, ∀ k : Fin 6, X86.vpn (stack i - 8*(k.val+1)) = X86.vpn (stack i) := by decide
    exact all i ⟨k,hk⟩
  refine ⟨by omega,f,by rw [page]; exact look,d,allowed,?_⟩
  unfold X86.vpn at page
  omega

/-- Two stack translations (read and write at RSP) suffice for all six
save/restore locations. Argument addresses are derived from the ABI. -/
theorem entry {s : XSt} {i k : Bool} (args : abi (Low.view s) i k)
    (sp : s.r RSP = stack i) (df : s.df = false)
    (stackPage : ∀ w, Low.Hit s.m (stack i) w)
    (cur : Low.Hit s.m (8 * slot i) true) (peer : Low.Hit s.m (8 * slot (!i)) false)
    (dest : Low.Hit s.m (8 * result) true) (rip : UInt64) :
    Low.WrappedEntry s ∧ Hardware.SysVLeaf.entry (proj s rip) := by
  have a : s.r 7 = slot i := args.1
  have b : s.r 6 = slot (!i) := args.2.1
  have c : s.r 1 = result := args.2.2.2
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,df⟩
  · rw [sp]; cases i <;> decide
  · intro j hj w; rw [sp]; exact stack_hit (stackPage w) j hj
  · rw [sp]; exact stackPage false
  · rw [a,b]; exact distinct i
  · rw [a]; exact cur
  · rw [b]; exact peer
  · rw [c]; exact dest
  · unfold Low.Outside; rw [sp,a]; cases i <;> decide
  · unfold Low.Outside; rw [sp,b]; cases i <;> decide
  · unfold Low.Outside; rw [sp,c]; cases i <;> decide
  · change (UInt64.ofNat (s.r RSP)).toNat % 16 = 8
    rw [sp]; cases i <;> decide

/-- A pre-existing cached stack mapping survives all native body calls.
The paired supervisor does not change CR3 in this body-only witness. -/
private theorem stack_context {initial : XSt} (ready : Translation initial)
    (df : initial.df = false) (pages : ∀ i w, Low.Hit initial.m (stack i) w)
    (keep : Nat → Bool) (n : Nat) :
    (input initial keep n).df = false ∧ ∀ i w, Low.Hit (input initial keep n).m (stack i) w := by
  induction n with
  | zero => exact ⟨df,pages⟩
  | succ n ih =>
    have pr := evaluate_preserved (input_entry ready keep n)
    exact ⟨(evaluate_sound (input initial keep n)).df.trans ih.1,fun i w => pr.hit (ih.2 i w)⟩

private def prepare (s : XSt) (i : Bool) (gp : Nat) := (s.set RSP (stack i)).set GP gp

private theorem prepare_args {s : XSt} {i k : Bool} (args : abi (Low.view s) i k) (gp : Nat) :
    abi (Low.view (prepare s i gp)) i k := args

private theorem prepare_entry {s : XSt} {i k : Bool} (args : abi (Low.view s) i k)
    (bodyEntry : Low.Entry s) (df : s.df = false) (page : ∀ w, Low.Hit s.m (stack i) w)
    (gp : Nat) (rip : UInt64) : Low.WrappedEntry (prepare s i gp) ∧
      Hardware.SysVLeaf.entry (proj (prepare s i gp) rip) := by
  have a : s.r 7 = slot i := args.1
  have b : s.r 6 = slot (!i) := args.2.1
  have c : s.r 1 = result := args.2.2.2
  refine entry (prepare_args args gp) rfl df page ?_ ?_ ?_ rip
  · rw [← a]; exact bodyEntry.current
  · rw [← b]; exact bodyEntry.peer
  · rw [← c]; exact bodyEntry.result

private theorem body_agrees {s t : XSt} {n : Nat} (e : Low.Entry s)
    (h : XSteps body 0 s 11 t n) : t.m.mem = Low.writes s ∧ n = ticks (s.m.mem (8*s.r 6)) := by
  obtain ⟨v,run,mem,_⟩ := Low.run e
  obtain ⟨rfl,rfl⟩ := evaluate_agrees h
  obtain ⟨rfl,count⟩ := evaluate_agrees run
  exact ⟨mem,count.symm⟩

private theorem isolated {len : Nat} (h : History len) (n : Nat) (hn : n < len)
    (gp : Nat) (rip : UInt64)
    (en : Low.WrappedEntry (prepare (h.input n) (h.caller n) gp))
    (sv : Hardware.SysVLeaf.entry (proj (prepare (h.input n) (h.caller n) gp) rip)) :
    ∃ z, XSteps program 0 (prepare (h.input n) (h.caller n) gp) 24 z (7+h.retired n+6) ∧
      (∀ i, (Low.view z).mem (slot i) = (Low.view (h.output n)).mem (slot i)) ∧
      (Low.view z).mem result = (Low.view (h.output n)).mem result := by
  obtain ⟨z,run,_,_,_,_,_,mem,_⟩ := Low.wrapped en _ sv
  obtain ⟨eq,ct⟩ := body_agrees (h.entry n hn) (h.call n hn)
  have outside (j) (out : Low.Outside (prepare (h.input n) (h.caller n) gp) (8*j)) :
      (Low.view z).mem j = (Low.view (h.output n)).mem j := by
    change z.m.mem (8*j) = (h.output n).m.mem (8*j)
    rw [mem _ out,eq]; rfl
  refine ⟨z,?_,?_,?_⟩
  · rw [ct]; exact run
  · intro i; apply outside
    change 8 * slot i < stack (h.caller n) - 48 ∨ stack (h.caller n) + 8 ≤ 8 * slot i
    cases h.caller n <;> cases i <;> decide
  · apply outside
    change 8 * result < stack (h.caller n) - 48 ∨ stack (h.caller n) + 8 ≤ 8 * result
    cases h.caller n <;> decide

/-- Existential execution, not just a conditional theorem about a supplied
history. External setup can vary the incoming GP and stack per call. The
inter-call environment need preserve only the two slots. -/
theorem realize {initial : XSt} (start : Init system (Low.view initial)) (ready : Translation initial)
    (df : initial.df = false) (pages : ∀ i w, Low.Hit initial.m (stack i) w)
    (keep : Nat → Bool) (fuel : Nat) (gp : Nat → Nat) (rip : Nat → UInt64) :
    let h := drive initial keep fuel start ready
    ∃ w : Calls (count initial keep fuel), w.caller = h.caller ∧ w.keep = keep ∧
      (∀ n, (w.before n).m.mem = (h.input n).m.mem ∧ (w.before n).r GP = gp n ∧
        w.rip n = rip n) ∧
      ∀ n, n < count initial keep fuel → w.retired n = 7 + h.retired n + 6 ∧
        (Low.view (w.after n)).mem result = (Low.view (h.output n)).mem result := by
  intro h
  let len := count initial keep fuel
  let ins := fun n => prepare (h.input n) (h.caller n) (gp n)
  have entries (n) (hn : n < len) : Low.WrappedEntry (ins n) ∧
      Hardware.SysVLeaf.entry (proj (ins n) (rip n)) := by
    have ctx := stack_context ready df pages keep n
    exact prepare_entry (h.args n hn) (h.entry n hn) ctx.1 (ctx.2 _) _ _
  have actual (n : Nat) : ∃ z, n < len →
      XSteps program 0 (ins n) 24 z (7+h.retired n+6) ∧
      (∀ i, (Low.view z).mem (slot i) = (Low.view (h.output n)).mem (slot i)) ∧
      (Low.view z).mem result = (Low.view (h.output n)).mem result := by
    by_cases hn : n < len
    · obtain ⟨en,sv⟩ := entries n hn
      obtain ⟨z,run⟩ := isolated h n hn (gp n) (rip n) en sv
      exact ⟨z,fun _ => run⟩
    · exact ⟨initial,fun le => False.elim (hn le)⟩
  let outs := fun n => Classical.choose (actual n)
  have spec (n) (hn : n < len) := Classical.choose_spec (actual n) hn
  let calls : Calls len := {
    before := ins, after := outs, retired := fun n => 7+h.retired n+6, rip := rip,
    caller := h.caller, keep := h.keep, initial := h.initial, first := h.first,
    args := fun n hn => prepare_args (h.args n hn) _,
    entry := fun n hn => (entries n hn).1, sysv := fun n hn => (entries n hn).2,
    run := fun n hn => (spec n hn).1,
    rely := fun n hn i => (congrFun (h.setup n hn) (slot i)).trans
      ((spec n (by omega)).2.1 i).symm,
    dispatch := fun n hn => (h.dispatch n hn).trans
      (congrArg BootExecution.decode (spec n (by omega)).2.2.symm),
    active := fun n hn eq => h.active n hn ((spec n (by omega)).2.2.symm.trans eq) }
  exact ⟨calls,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,fun n hn => ⟨rfl,(spec n hn).2.2⟩⟩

end FormLang.Architecture.BootWrapped
