import FormLang.Architecture.ServicePilotLoadedText
import FormLang.Architecture.ServicePilotResetHits

/-! Instruction-fetch queries on the sequential pilot run. Each query starts
from the actual prefix state, including its PSC and the tables' A/D bits.
The query's resulting state is not threaded into `XSteps`. In particular,
these statements do not model interleaved fetches or a separate iTLB. -/
namespace FormLang.Architecture.ServicePilotTextFetch
open Backend.X64 X86 X86.Ni BootCacheLive
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant)
open ServicePilotDenied (cert_check tbase)
open ServicePilotTrapLink (entry_same' tables_upd')
open ServicePilotFetchResidue (xfetch fetchStep fmiss_fst fetch_reads)
open ServicePilotGuestDecode (Entry leave)
open ServicePilotGuestDecode renaming Run → GuestRun
open ServicePilotCallWarm (prime prime_ready)
open ServicePilotCallWarm renaming post → afterCall

variable {b : ByteArray} {t : Tenant} {va : Nat}

/-- Physical identity and the word read from this state's memory at each
byte address of the text segment, including the gap between the decoders. -/
def Text (y : XSt) : Prop := ∀ ⦃va : Nat⦄, 0x200000 ≤ va → va < 0x2001a2 →
  (xfetch y.m va).1 = some va ∧ (fetchStep y.m va).1 = some (y.m.mem va)

private theorem text_idx (page : vpn va = vpn 0x200000) (l : Nat) :
    idx va l = idx 0x200000 l := by
  change va / 2^12 = 0x200000 / 2^12 at page
  simp only [idx, Nat.pow_add, ← Nat.div_div_eq_div_mul, page]

private theorem upper (cert : Sys.KBootPages.check b = true) (page : vpn va = vpn 0x200000)
    (t : Tenant) (l : Nat) (hl : l+1 ≤ 3) {m : Nat → Nat} (tables : Tables b m) :
    let e := m (tbase t (l+1) + idx va (l+1))
    present e = true ∧ psBit e = false ∧ wBit e = true ∧ uBit e = true ∧
      xdBit e = false ∧ nextBase e = tbase t l := by
  have eq := entry_same' cert tables t (3-(l+1)) (by omega) _ (idx_lt va (l+1))
  change Same (m (tbase t (l+1) + idx va (l+1))) _ at eq
  dsimp only
  rw [same_present eq, same_ps eq, same_w eq, same_u eq, same_xd eq, same_nb eq, text_idx page]
  have levels : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases levels with rfl | rfl | rfl <;> cases t <;> decide

/-- Follow PML4[0], PDPT[0], PD[1], PT[0] with the updated memory at each
level. The last entry is the shared, executable, read-only user page. -/
private theorem text_walk (cert : Sys.KBootPages.check b = true) (page : vpn va = vpn 0x200000)
    (t : Tenant) : ∀ l, l ≤ 3 → ∀ m, Tables b m →
      (walkL va l (tbase t l) true true false m).1 =
        some ⟨0x200000,false,true,false,tbase t 0,false,0⟩
  | 0, _, m, tables => by
    have slot : idx va 0 = 0 := text_idx page 0
    have eq : Same (m (tbase t 0 + 0)) 0x200005 :=
      entry_same' cert tables t 3 (by decide) 0 (by decide)
    have p := (same_present eq).trans (show present 0x200005 = true by decide)
    rw [walkL, slot, ite_eq_left p]
    simp only [same_nb eq, same_w eq, same_u eq, same_g eq, same_xd eq, same_pk eq]
    simp only [Nat.add_zero]
    rfl
  | l+1, hl, _, tables => by
    obtain ⟨p, ps, w, u, nx, nb⟩ := upper cert page t l hl tables
    rw [ServicePilotSupContext.walkL_next _ _ _ _ _ _ _ p (by simp [ps]), nb, w, u, nx]
    exact text_walk cert page t l (by omega) _ (tables_upd' tables _)

/-- A miss can start from a populated, sound PSC. The post-walk read still
returns the original word because the successful fetch is off the tables. -/
theorem on_miss {s : MSt} (ready : Ready b t s) (lo : 0x200000 ≤ va) (hi : va < 0x2001a2)
    (miss : look s.tlb (pcid s) (vpn va) = none) :
    (xfetch s va).1 = some va ∧ (fetchStep s va).1 = some (s.mem va) := by
  have page : vpn va = vpn 0x200000 := by unfold vpn; omega
  have hw : (walkFrom s va).1 = some ⟨0x200000,false,true,false,tbase t 0,false,0⟩ := by
    rw [ServicePilotResetHits.walkFrom_leaf ready.psc, ready.live.activeRoot]
    exact text_walk (cert_check ready.live.certified) page t 3 (by decide) s.mem ready.live.tables
  have permit : fetchAllowed s true false = true := by simp [fetchAllowed, ready.user]
  have ok : (xfetch s va).1 = some va := by
    simp only [xfetch, show ¬ KBASE ≤ va by unfold KBASE; omega, ite_false, miss,
      fmiss_fst, hw, permit, ite_true, show 0x200000 + va % 4096 = va by omega]
  exact ⟨ok, (fetch_reads ready va ok).1⟩

/-! `Ready` alone does not exclude an old TLB entry masking the RX walk.
Here the entry is absent at RET by the wrapper's TLB equality. No `XInstr`
can evict an entry, so it must also have been absent at every prefix. -/

private def Cold (s : MSt) : Prop := ∀ tag, s.tlb tag (vpn 0x200000) = none

private theorem of_cold {y : XSt} (ready : Ready b t y.m) (cold : Cold y.m) : Text y := by
  intro va lo hi
  apply on_miss ready lo hi
  have page : vpn va = vpn 0x200000 := by unfold vpn; omega
  unfold Cold at cold
  simp only [look, page, cold]

private theorem exec_keeps {x : XSt} {tag v : Nat} (i : XInstr) (h : x.m.tlb tag v ≠ none) :
    (exec1 i x).m.tlb tag v ≠ none := by
  have keep {s : MSt} {a wr result} (eq : xlate s a wr = result) (hs : s.tlb tag v ≠ none) :
      result.2.1 tag v ≠ none := eq ▸ xlate_keeps s a wr tag v hs
  cases i <;> try exact h
  case cmovb => simp only [exec1]; split <;> exact h
  all_goals
    simp only [exec1, x86, XSt.set, X86.step, subLd, subSt]
    split <;> rename_i eq <;> exact keep eq h

theorem tlb_none_before {P p y r z n tag v} (path : XSteps P p y r z n)
    (cold : z.m.tlb tag v = none) : y.m.tlb tag v = none := by
  induction path with
  | refl => exact cold
  | @step _ _ i _ _ _ _ _ _ _ ih =>
    exact Decidable.byContradiction fun h => exec_keeps i h (ih cold)

private theorem cold_before {P p y r z n} (path : XSteps P p y r z n) (cold : Cold z.m) :
    Cold y.m := fun tag => tlb_none_before path (cold tag)

theorem of_empty {y : XSt} (ready : Ready b t y.m) (empty : y.m.tlb = fun _ _ => none) :
    Text y := of_cold ready (fun tag => by rw [empty])

/-- Any other path from the same start can only be a prefix: the terminal
RET has no ordinary successor. -/
private theorem suffix {P p x j y r z n m} (stop : fetchX P r = some .ret)
    (whole : XSteps P p x r z n) (seg : XSteps P p x j y m) : ∃ k, XSteps P j y r z k := by
  induction seg generalizing n with
  | refl => exact ⟨_, whole⟩
  | step f a _ ih =>
    cases whole with
    | refl => rw [stop] at f; cases f; cases a
    | step f' a' rest =>
      rw [f] at f'; cases f'
      rw [a] at a'; cases a'
      exact ih rest

variable {q : Sys.KService.Request} {x y z : XSt} {n : Nat}

private theorem prime_cold (e : Entry b q x) : Cold (prime x).m := by
  intro tag
  change (xmiss x.m 0x201000 false).2.1 tag (vpn 0x200000) = none
  rw [ServicePilotTlbKeep.xmiss_other _ _ _ (by decide), e.ht]

private theorem ret_cold (e : Entry b q x) (r : GuestRun b q x z n) : Cold z.m := by
  let u := (prime x).set 0 0x200005
  let v := u.set RSP (u.r RSP - 8)
  have addr : v.m.reg RSP = 0x204ff8 := by
    change v.r RSP = _
    have sp : (prime x).r RSP = 0x205000 := e.sp
    simp [v, u, show RSP ≠ 0 by decide, sp]
  intro tag
  rw [r.returned.stable.tlb]
  refine (ServicePilotTlbKeep.step_keep (i := .st RSP 0) trivial v.m (q := tag)
    (v := vpn 0x200000) ?_).trans (prime_cold e tag)
  intro a h
  change some (v.m.reg RSP) = some a at h
  rw [addr] at h; cases h; decide

/-- Before CALL, after the explicit data read fill. -/
theorem call (e : Entry b q x) : Text (prime x) :=
  of_cold (prime_ready e.ready) (prime_cold e)

/-- Every machine prefix from the CALL's destination, including the empty
prefix and the full path to RET. No byte check or extra TLB premise is needed. -/
theorem steps (e : Entry b q x) (r : GuestRun b q x z n) {j m}
    (seg : XSteps Invoke.program 0 (afterCall x) j y m) : Text y := by
  obtain ⟨_, rest⟩ := suffix r.returned.atRet r.path seg
  have ready := ServicePilotInvokeReady.ready_prefix r.warm.ready (by rw [r.warm.rsp]; decide) seg
  exact of_cold ready (cold_before rest (ret_cold e r))

/-- A checked byte prefix suffices, without a supplied instruction path. -/
theorem every_prefix (ok : ServicePilotCode.check b) (e : Entry b q x) (r : GuestRun b q x z n)
    {pc m} (seg : ServicePilotInvokeBytes.Trace b 0x200030 (afterCall x) pc y m) : Text y := by
  obtain ⟨ready, _, _, _, _, _, rest⟩ := ServicePilotGuestDecode.every_prefix ok r seg
  exact of_cold ready (cold_before rest (ret_cold e r))

open ServicePilotWitnessElf (pilot)

/-- The shipped image supplies the byte check for a RAM-decoded prefix. -/
theorem loaded_prefix (ram : BootByteWalk.Bytes) (e : Entry pilot q x) (r : GuestRun pilot q x z n)
    {pc m} (seg : ServicePilotLoadedText.Trace (ServicePilotLoadedRun.load pilot ram)
      0x200030 (afterCall x) pc y m) : Text y :=
  every_prefix ServicePilotInvokeBytes.pilot_check e r ((ServicePilotLoadedText.trace_iff ram).1 seg)

theorem ret (e : Entry b q x) (r : GuestRun b q x z n) : Text z := steps e r r.path

/-- The INT 129 site after RET has adjusted the stack pointer. -/
theorem interrupt (e : Entry b q x) (r : GuestRun b q x z n) : Text (leave z) :=
  of_cold r.ready (ret_cold (z := z) e r)

#print axioms on_miss
#print axioms call
#print axioms steps
#print axioms every_prefix
#print axioms loaded_prefix
#print axioms ret
#print axioms interrupt

end FormLang.Architecture.ServicePilotTextFetch
