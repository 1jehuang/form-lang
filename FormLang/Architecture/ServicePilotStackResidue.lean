import FormLang.Architecture.ServicePilotDenied
import FormLang.Architecture.ServicePilotStubScan
import FormLang.Architecture.ServicePilotStoreTargets

/-! Per-request supervisor stack residue.

The previous tenant's trap/handler path writes the RSP0 stack page (stub slots
0x10cfc8/0x10cfd0, the hardware frame [0x10cfd8,0x10d000), the saved frame
[0x10cf50,0x10d000) and the native `save` pushes, all inside page 0x10c000) and
the enter_guest stack `pilot_sp` / [0x117020,0x11b020). The reset/scrub proofs
clear the saved frame (`ServicePilotStoreTargets.endService_targets`) but not
every stack word. This file closes the gap by unreachability instead of
scrubbing:

* `walk_avoids`: no checked `Walk` under either tenant root reaches a
  `Residue` byte (the whole RSP0 page [0x10c000,0x10d000) and
  [0x117000,0x11b020)), for any access kind;
* `xlate_reach` / `xlate_avoids`: on the actual `X86.xlate` projection, every
  successful CPL3 translation from `BootCacheWalk.Ready b t s` (either tenant,
  TLB hit, miss, or direct-map) lands in the shared code page or `t`'s private
  pages, hence never in `Residue` and never in a table page;
* `ld_reads`: a successful CPL3 `ld` returns exactly `s.mem p` for such a `p`,
  so the loaded value never depends on any `Residue` word; `ld_residue_free`:
  two states that differ only on `Residue` load the same value;
* `trap_writes_residue`: the stub slots (`ServicePilotStubScan.delivered`) and
  the saved frame / denial delivery writes (`ServicePilotDenied.Writable`) are
  `Residue`, the `current` word or table pages, so all stack words the trap path
  writes are covered by the above.

Assumptions: `Ready b t s` at the next tenant's access (checked image `accept`,
live tables, PSC soundness, `BootCache.Safe` TLB, CPL3), as produced by
`Ready.initial`/`Ready.switch`. Only data accesses (`ld`/`st` via `xlate`) are
covered; fetches go through the same `Walk` confinement (`walk_avoids` is
access-kind generic) but no fetch-step projection is stated here. Side channels
(cache/timing state `dc`) are out of scope. -/
namespace FormLang.Architecture.ServicePilotStackResidue
open X86 Sys.KBootPages BootCacheLive

/-- Supervisor stack bytes possibly written by a prior tenant's trap path:
the RSP0 stack page and `pilot_sp` plus the enter_guest stack. -/
def Residue (a : Nat) : Prop :=
  (0x10c000 ≤ a ∧ a < 0x10d000) ∨ (0x117000 ≤ a ∧ a < 0x11b020)

/-- Bytes reachable by tenant `t`'s CPL3 data accesses. -/
def Reach (t : Tenant) (p : Nat) : Prop :=
  (0x200000 ≤ p ∧ p < 0x201000) ∨ privateByte t p

theorem reach_not_residue {t : Tenant} {p : Nat} (h : Reach t p) : ¬ Residue p := by
  unfold Reach Residue at *
  cases t <;> simp [privateByte, Sys.KBootPages.root] at h ⊢ <;> omega

theorem reach_not_table {t t' : Tenant} {p : Nat} (h : Reach t p) :
    ¬ ServicePilotDenied.TableByte t' p := by
  unfold Reach ServicePilotDenied.TableByte at *
  cases t <;> cases t' <;> simp [privateByte, Sys.KBootPages.root] at h ⊢ <;> omega

theorem walk_reach {b : ByteArray} (cert : check b) {t : Tenant} {k : Access} {v p : Nat}
    (w : Walk b (Sys.KBootPages.root t) k v p) : Reach t p := by
  rcases confinement cert t k v p w with ⟨a, c, _⟩ | ⟨h, _⟩
  · exact Or.inl ⟨a, c⟩
  · exact Or.inr h

/-- No checked walk under either root, of any access kind, reaches residue. -/
theorem walk_avoids {b : ByteArray} (cert : accept b = true) (t : Tenant) {k : Access}
    {v p : Nat} (w : Walk b (Sys.KBootPages.root t) k v p) : ¬ Residue p :=
  reach_not_residue (walk_reach (ServicePilotDenied.cert_check cert) w)

/-- Every successful CPL3 translation from `Ready` lands in `Reach t`. -/
theorem xlate_reach {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    {va p : Nat} {wr : Bool} (ok : (xlate s va wr).1 = some p) : Reach t p := by
  have cert := ServicePilotDenied.cert_check h.live.certified
  by_cases hk : KBASE ≤ va
  · simp [xlate, hk, h.user] at ok
  by_cases hh : hitOk s va wr = true
  · simp only [xlate, hk, hh, ite_false, ite_true] at ok
    cases hit : look s.tlb (pcid s) (vpn va) with
    | none => simp [hitOk, hit] at hh
    | some e =>
      simp only [hit, Option.getD_some] at ok
      split at ok
      · next al =>
        have p' := Option.some.inj ok
        subst p'
        have u : uBit e = true := by
          cases hu : uBit e <;> simp [allowed, h.user, hu] at al ⊢
        unfold look at hit
        cases ht : s.tlb (pcid s) (vpn va) with
        | none =>
          rw [ht] at hit
          have g := h.tlb.globals _ _ hit
          simp [u] at g
        | some x =>
          simp only [ht, Option.some.injEq] at hit
          subst x
          have f := h.tlb.localFrame _ _ ht u
          have off := Nat.mod_lt va (by decide : 0 < 4096)
          unfold Reach
          cases t <;> simp [privateByte, Sys.KBootPages.root] at f ⊢ <;> omega
      · cases ok
  · have hm : xlate s va wr = xmiss s va wr := by simp [xlate, hk, hh]
    rw [hm] at ok
    exact walk_reach cert (BootCacheWalk.xmiss_walk h.live h.psc h.user va wr p ok)

theorem xlate_avoids {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    {va p : Nat} {wr : Bool} (ok : (xlate s va wr).1 = some p) : ¬ Residue p :=
  reach_not_residue (xlate_reach h ok)

/-- The memory a read translation hands to `ld` agrees with `s.mem` off table pages. -/
theorem xlate_read_mem {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (va a : Nat) :
    (xlate s va false).2.2.2 a = s.mem a ∨ ServicePilotDenied.TableByte t a := by
  have ww := ServicePilotDenied.walkFrom_writes h.live h.psc va a
  by_cases hk : KBASE ≤ va
  · simp [xlate, hk]
  by_cases hh : hitOk s va false = true
  · simp [xlate, hk, hh]
  rw [show xlate s va false = xmiss s va false by simp [xlate, hk, hh]]
  unfold xmiss
  generalize walkFrom s va = r at ww ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ww
  · dsimp only
    split
    · exact ww
    · exact ww

/-- A successful CPL3 load from `Ready` returns `s.mem p` for a non-residue,
non-table `p` in the tenant's reachable set. -/
theorem ld_reads {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (rd ra : Nat) {p : Nat} (ok : (xlate s (s.reg ra) false).1 = some p) :
    (step (.ld rd ra) s).1.reg rd = s.mem p ∧ Reach t p ∧ ¬ Residue p := by
  have r := xlate_reach h ok
  have m := (xlate_read_mem h (s.reg ra) p).resolve_right (reach_not_table r)
  refine ⟨?_, r, reach_not_residue r⟩
  simp only [step]
  generalize xlate s (s.reg ra) false = x at ok m ⊢
  rcases x with ⟨_ | pa, tl, c, mm⟩
  · cases ok
  · cases ok
    simpa [upd] using m

/-- Noninterference of residue for loads: replacing any residue words (same
registers, TLB, PSC, CR3, CPL and all other memory) does not change the
translation outcome's address or the loaded value, provided both states are
`Ready` and translate to the same address. -/
theorem ld_residue_free {b : ByteArray} {t t' : Tenant} {s s' : MSt}
    (h : BootCacheWalk.Ready b t s) (h' : BootCacheWalk.Ready b t' s')
    (off : ∀ a, ¬ Residue a → s'.mem a = s.mem a) (rd ra : Nat) {p : Nat}
    (ok : (xlate s (s.reg ra) false).1 = some p)
    (ok' : (xlate s' (s'.reg ra) false).1 = some p) :
    (step (.ld rd ra) s').1.reg rd = (step (.ld rd ra) s).1.reg rd := by
  rw [(ld_reads h' rd ra ok').1, (ld_reads h rd ra ok).1]
  exact off p (xlate_avoids h ok)

/-- Trap-path stack writes: the two stub slots lie in the RSP0 residue page. -/
theorem stub_slots_residue (g : BootGate.Gate) :
    ∀ q ∈ [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector g)], ∀ k < 8,
      Residue (q.1 + k) := by
  intro q hq k hk
  have := (ServicePilotStubScan.miss_saved g q hq k hk).1
  have := (ServicePilotStubScan.miss_saved g q hq k hk).2.1
  unfold Residue; omega

/-- Everything a denial delivery writes is residue, `current`, or table pages;
the saved frame and `savedSP`/`superStack` are residue. -/
theorem trap_writes_residue (t : Tenant) (a : Nat) (w : ServicePilotDenied.Writable t a) :
    Residue a ∨ a = BootInterrupt.current ∨ ServicePilotDenied.TableByte t a := by
  rcases w with w | w | w
  · exact Or.inr (Or.inr w)
  · exact Or.inr (Or.inl w)
  · rw [ServicePilotDenied.frame_val] at w; left; unfold Residue; omega

theorem regions_residue (a : Nat)
    (h : (ServicePilotStoreTargets.frameA.1 ≤ a ∧ a < ServicePilotStoreTargets.frameA.2) ∨
      (ServicePilotStoreTargets.savedSP.1 ≤ a ∧ a < ServicePilotStoreTargets.savedSP.2) ∨
      (ServicePilotStoreTargets.superStack.1 ≤ a ∧ a < ServicePilotStoreTargets.superStack.2)) :
    Residue a := by
  simp only [ServicePilotStoreTargets.frameA, ServicePilotStoreTargets.savedSP,
    ServicePilotStoreTargets.superStack] at h
  unfold Residue; omega

/-- Main statement: after a request retires, the next tenant (either root,
from `Ready`) cannot read any word the previous tenant's trap/handler path left
in the RSP0 stack or enter_guest stack: every successful CPL3 load returns a
word outside `Residue`, and all such regions are unreachable by checked walks. -/
theorem no_residue_readable {b : ByteArray} {t : Tenant} {s : MSt}
    (h : BootCacheWalk.Ready b t s) (rd ra : Nat) {p : Nat}
    (ok : (xlate s (s.reg ra) false).1 = some p) :
    (step (.ld rd ra) s).1.reg rd = s.mem p ∧ ¬ Residue p ∧
      ∀ t' k v q, Walk b (Sys.KBootPages.root t') k v q → ¬ Residue q :=
  let r := ld_reads h rd ra ok
  ⟨r.1, r.2.2, fun t' _ _ _ w => walk_avoids h.live.certified t' w⟩

end FormLang.Architecture.ServicePilotStackResidue
