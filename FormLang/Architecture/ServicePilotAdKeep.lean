import FormLang.Architecture.ServicePilotKeptBoot

/-! The `ADKeep` premise of `ServicePilotKeptBoot`.

Result: `ADKeep .a` is *not* derivable from the walk write sets, and it is false on
the loaded pilot image. A's table pages `TableByte .a` = [0x103000, 0x107000) lie
inside `Guard` (`table_guard`), so disjointness fails, and the loaded PML4 word
0x103000 is `0x104007` (present, A clear: `image_pml4`), so the A bit is not
already set either. A cold user walk through PML4 entry 0 (`va` = 0x200000)
rewrites that word to `0x104027` (`cold_walk_sets_A`, `adKeep_false`).

Positive part, for whatever replacement invariant is chosen:
* `Fixed v`: present entries already carry A and D.
* `walkL_fixed`, `xlate_fixed`: a translation leaves every `Fixed` word unchanged
  (the leaf's D write lands on a present word, `walkL_leaf_present`), with no
  table-address reasoning.
* `adKeep_of_fixed`, `step_keeps_fixed`, `guest_run_fixed`: under `Ready` and
  `Fixed` on every guarded word, each guest step (hence a run) `Keeps` guarded
  words; `Fixed` propagates along `Keeps`.
* `entryB_load_trace_fixed`: `entryB_load_trace` without `ADKeep`/`GuestOk`,
  premised on `Ready` per step and `Fixed` on the loaded guarded words. That
  premise is false for `pilot` (`image_not_fixed`), so this is conditional.

The real fix is upstream: `Kept` (exact equality with the image) must be weakened
to `SameMem`-style agreement (equal except A/D bits) on the table cells, which
the walks do preserve (`BootCacheLive.xlate_same`). -/
namespace FormLang.Architecture.ServicePilotAdKeep
open Backend.X64 Backend.X64.Dispatch.Low X86
open BootInterrupt (regs)
open BootByteWalk (Bytes word)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerReady (runPre setup yieldTail FlagsOnly)
open ServicePilotEarlyPath (Pre runOps path)
open ServicePilotIretFields (iretCheck gdt gdtLimit)
open ServicePilotPublishB (pilotSite)
open ServicePilotFrameBLoad (Guard)
open ServicePilotKeptBoot (Keeps ADKeep EarlyKey runG early_keeps trap_stub_keeps
  entryB_from_load reach_not_guard)
open Sys.KBootPages (Tenant)

/-! ## Words the walk cannot change -/

/-- A present entry that already has A and D set. -/
def Fixed (v : Nat) : Prop := present v = true → aBit v = true ∧ dBit v = true

theorem walkL_fixed (va : Nat) (a : Nat) : ∀ l b w u x (mem : Nat → Nat),
    (present (mem a) = true → aBit (mem a) = true) → (walkL va l b w u x mem).2.2 a = mem a
  | 0, b, w, u, x, mem, h => by
    rw [walkL]; split
    · rename_i hp
      simp only [upd]; split
      · rename_i e; subst e; simp [setA, h hp]
      · rfl
    · rfl
  | l+1, b, w, u, x, mem, h => by
    rw [walkL]; split
    · rename_i hp
      have m1 : upd mem (b + idx va (l+1)) (setA (mem (b + idx va (l+1)))) a = mem a := by
        simp only [upd]; split
        · rename_i e; subst e; simp [setA, h hp]
        · rfl
      simp only; split
      · exact m1
      · simp only
        rw [walkL_fixed va a l _ _ _ _ _ (by rw [m1]; exact h), m1]
    · rfl

theorem walkL_leaf_present (va : Nat) : ∀ l b w u x (mem : Nat → Nat) (L : Leaf),
    (walkL va l b w u x mem).1 = some L → present (mem L.addr) = true
  | 0, b, w, u, x, mem, L, h => by
    rw [walkL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · cases h
  | l+1, b, w, u, x, mem, L, h => by
    rw [walkL] at h; split at h
    · rename_i hp
      simp only at h; split at h
      · simp only [Option.some.injEq] at h; subst h; exact hp
      · have := walkL_leaf_present va l _ _ _ _ _ L h
        simp only [upd] at this; split at this
        · rename_i e; rw [e]; exact hp
        · exact this
    · cases h

/-- Any translation leaves `Fixed` words unchanged. -/
theorem xlate_fixed (s : MSt) (va : Nat) (wr : Bool) (a : Nat) (h : Fixed (s.mem a)) :
    (xlate s va wr).2.2.2 a = s.mem a := by
  have ww : (walkFrom s va).2.2 a = s.mem a :=
    walkL_fixed va a _ _ _ _ _ _ (fun p => (h p).1)
  by_cases hk : KBASE ≤ va
  · simp [xlate, hk]
  by_cases hh : hitOk s va wr = true
  · simp [xlate, hk, hh]
  rw [show xlate s va wr = xmiss s va wr by simp [xlate, hk, hh]]
  unfold xmiss
  have lp : ∀ L, (walkFrom s va).1 = some L → present (s.mem L.addr) = true :=
    fun L e => walkL_leaf_present va _ _ _ _ _ _ L e
  generalize e : walkFrom s va = r at ww lp ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ww
  · dsimp only at ww lp ⊢
    split
    · cases wr
      · exact ww
      · simp only [ite_true, upd]; split
        · rename_i ea; subst ea
          simp [setD, ww, (h (lp L rfl)).2]
        · exact ww
    · exact ww

/-- `ADKeep` (indeed full `Keeps`) for one step when all guarded words are `Fixed`. -/
theorem step_keeps_fixed {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (fx : ∀ a, Guard a → Fixed (s.mem a)) (op : Insn) : Keeps s.mem (step op s).1.mem := by
  intro a g
  have m := fun va wr => xlate_fixed s va wr a (fx a g)
  cases op with
  | ld rd ra =>
    have m := m (s.reg ra) false
    simp only [step]
    generalize xlate s (s.reg ra) false = x at m ⊢
    rcases x with ⟨_ | pa, tl, c, mm⟩ <;> exact m
  | st ra rs =>
    have m := m (s.reg ra) true
    have reach : ∀ pa, (xlate s (s.reg ra) true).1 = some pa → a ≠ pa := fun pa ok e =>
      reach_not_guard (ServicePilotStackResidue.xlate_reach h ok) (e ▸ g)
    simp only [step]
    generalize xlate s (s.reg ra) true = x at m reach ⊢
    rcases x with ⟨_ | pa, tl, c, mm⟩
    · exact m
    · simp only [X86.upd, reach pa rfl, ite_false]; exact m
  | wrmsr => simp only [step]; split <;> (try split) <;> rfl
  | _ => rfl

theorem adKeep_of_fixed {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (fx : ∀ a, Guard a → Fixed (s.mem a)) (op : Insn) : ADKeep t s (step op s).1 :=
  fun a g _ => step_keeps_fixed h fx op a g

/-- `Ready` at every step of a guest run (no `ADKeep`). -/
def GuestReady (b : ByteArray) (t : Tenant) : List Insn → MSt → Prop
  | [], _ => True
  | op :: L, s => BootCacheWalk.Ready b t s ∧ GuestReady b t L (step op s).1

theorem guest_run_fixed {b : ByteArray} {t : Tenant} :
    ∀ (L : List Insn) (s : MSt), GuestReady b t L s → (∀ a, Guard a → Fixed (s.mem a)) →
      Keeps s.mem (runG L s).mem
  | [], s, _, _ => Keeps.refl s.mem
  | op :: L, s, ⟨r, ok⟩, fx => by
    have k := step_keeps_fixed r fx op
    have fx' : ∀ a, Guard a → Fixed ((step op s).1.mem a) := fun a g => by
      rw [k a g]; exact fx a g
    exact k.trans (guest_run_fixed L _ ok fx')

/-- `entryB_load_trace` with `ADKeep` replaced by `Fixed` on the loaded guarded words. -/
theorem entryB_load_trace_fixed {s zf : XSt} {ram : Bytes} {b : ByteArray}
    (fx : ∀ a, Guard a → Fixed (word (load pilot ram) a))
    (Le : List (Nat × Nat)) (hLe : ∀ q ∈ Le, EarlyKey q.1)
    (g0 : MSt) (hg0 : g0.mem = Le.foldl (fun m q => X86.upd m q.1 q.2) (word (load pilot ram)))
    (G : List Insn) (gok : GuestReady b .a G g0)
    (Mt : Nat → Nat) (gt : BootGate.Gate)
    (dw : ∀ a, ¬ ServicePilotDenied.Writable .a a → Mt a = (runG G g0).mem a)
    (ad : ∀ a, Guard a → ServicePilotDenied.TableByte .a a → Mt a = (runG G g0).mem a)
    (hs : s.m.mem = [((0x10cfd0:Nat),(0:Nat)),(0x10cfc8, BootGate.vector gt)].foldl
      (fun m q => X86.upd m q.1 q.2) Mt)
    (p : Pre s) (flags : FlagsOnly (runPre setup (runOps path s)) zf) :
    let x0 := runPre yieldTail zf
    let si := BootCallSite.issue pilotSite x0
    ∃ z, XSteps Dispatch.program 0 si 24 z (7 + Dispatch.ticks (si.m.mem (8*si.r 6)) + 6) ∧
      let y := exec1 .ret z
      let raw := y.m.mem
      let kb := ServicePilotReadyDerive.supervisor pilot raw .b
      BootCallSite.nextPC pilotSite y = 0x100337 ∧
      ∃ s0 st u, ServicePilotTenantB.pathT pilot ((BootCallSite.reload pilotSite y).r 0) raw kb =
          some (s0, u) ∧
        ServicePilotTenantB.restorePathB pilot raw kb = some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
        (∀ g ∈ regs, st.reg g = ServicePilotOnlyBRestore.saved raw (ServicePilotOnlyBRestore.slotOf g)) ∧
        iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  have e1 := early_keeps (word (load pilot ram)) Le hLe
  rw [← hg0] at e1
  have fx0 : ∀ a, Guard a → Fixed (g0.mem a) := fun a g => by rw [e1 a g]; exact fx a g
  have tr := trap_stub_keeps gt dw ad
  rw [← hs] at tr
  exact entryB_from_load p e1 (guest_run_fixed G g0 gok fx0) tr flags

/-! ## `ADKeep .a` fails on the pilot image -/

/-- A's table pages are guarded. -/
theorem table_guard {a : Nat} (h : ServicePilotDenied.TableByte .a a) : Guard a := by
  simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] at h; unfold Guard; omega

/-- The loaded PML4 entry 0 of A: present, user, writable, A clear. -/
theorem image_pml4 (ram : Bytes) : word (load pilot ram) 0x103000 = 0x104007 := by
  rw [ServicePilotFrameBLoad.guard_cold (by unfold Guard; omega) (by omega) (by omega) ram]
  have ok := ServicePilotWitnessElf.pilot_check
  simp only [ServicePilotOnly.check, Bool.and_eq_true] at ok
  have e := Sys.KBootPages.checked (ServicePilotDenied.cert_check ok.1.1.2) .a 0 (by decide) 0
    (by decide)
  simpa [Sys.KBootPages.entry, Sys.KBootPages.expected, Sys.KBootPages.root,
    BootCacheWalk.byteImageMem] using e

theorem image_not_fixed (ram : Bytes) : ¬ Fixed (word (load pilot ram) 0x103000) := by
  rw [image_pml4]; intro h; have := (h (by decide)).1; revert this; decide

theorem walkL_cases (va a : Nat) : ∀ l b w u x (mem : Nat → Nat),
    (walkL va l b w u x mem).2.2 a = mem a ∨ (walkL va l b w u x mem).2.2 a = setA (mem a)
  | 0, b, w, u, x, mem => by
    rw [walkL]; split
    · simp only [upd]; split
      · rename_i e; subst e; exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  | l+1, b, w, u, x, mem => by
    have sa : ∀ v, setA (setA v) = setA v := fun v => by
      unfold setA aBit; split <;> simp_all <;> omega
    rw [walkL]; split
    · simp only; split
      · simp only [upd]; split
        · rename_i e; subst e; exact Or.inr rfl
        · exact Or.inl rfl
      · simp only
        rcases walkL_cases va a l _ _ _ _ _ with h | h <;> rw [h] <;> simp only [upd] <;> split
        · rename_i e; subst e; exact Or.inr rfl
        · exact Or.inl rfl
        · rename_i e; subst e; exact Or.inr (sa _)
        · exact Or.inr rfl
    · exact Or.inl rfl

/-- A cold walk of 0x200000 from A's root on a word `0x104007` at 0x103000 sets A. -/
theorem cold_walk_sets_A (mem : Nat → Nat) (h : mem 0x103000 = 0x104007) (w u x : Bool) :
    (walkL 0x200000 3 0x103000 w u x mem).2.2 0x103000 = 0x104027 := by
  rw [walkL]
  have i3 : idx 0x200000 3 = 0 := by decide
  simp only [i3, Nat.add_zero, h, show present 0x104007 = true by decide, ite_true]
  have nb : (3 = 1 ∨ 3 = 2) = False := by simp
  simp only [nb, false_and, ite_false]
  have sa : setA 0x104007 = 0x104027 := by decide
  rcases walkL_cases 0x200000 0x103000 2 _ _ _ _ (upd mem 0x103000 (setA 0x104007)) with r | r <;>
    rw [r] <;> simp [upd, setA, aBit]

/-- `ADKeep .a` is false: a guest load of 0x200000 from a state whose guarded word
0x103000 holds the loaded image value, with a TLB miss and cold paging-structure
caches, changes that guarded, touched word. -/
theorem adKeep_false (s : MSt) (ram : Bytes) (rd ra : Nat)
    (hm : s.mem 0x103000 = word (load pilot ram) 0x103000) (hva : s.reg ra = 0x200000)
    (miss : hitOk s 0x200000 false = false)
    (cold : start s 0x200000 = (3, 0x103000, true, true, false)) :
    ¬ ADKeep .a s (step (.ld rd ra) s).1 := by
  intro ad
  rw [image_pml4] at hm
  have tb : ServicePilotDenied.TableByte .a 0x103000 := by
    simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root]; omega
  have k := ad 0x103000 (table_guard tb) ⟨ra, Or.inl tb⟩
  have hw : (walkFrom s 0x200000).2.2 0x103000 = 0x104027 := by
    unfold walkFrom; rw [cold]; exact cold_walk_sets_A _ hm _ _ _
  have hx : (xlate s 0x200000 false).2.2.2 0x103000 = 0x104027 := by
    have nk : ¬ KBASE ≤ 0x200000 := by decide
    rw [show xlate s 0x200000 false = xmiss s 0x200000 false by simp [xlate, nk, miss]]
    unfold xmiss
    generalize e : walkFrom s 0x200000 = r at hw
    rcases r with ⟨_ | L, c, m⟩
    · exact hw
    · dsimp only; split <;> exact hw
  have : (step (.ld rd ra) s).1.mem 0x103000 = 0x104027 := by
    simp only [step, hva]
    generalize xlate s 0x200000 false = x at hx
    rcases x with ⟨_ | pa, tl, c, mm⟩ <;> exact hx
  rw [this, hm] at k
  exact absurd k (by decide)

#print axioms xlate_fixed
#print axioms guest_run_fixed
#print axioms entryB_load_trace_fixed
#print axioms image_pml4
#print axioms adKeep_false

end FormLang.Architecture.ServicePilotAdKeep
