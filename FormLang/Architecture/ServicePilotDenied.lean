import FormLang.Architecture.BootCacheWalk
import FormLang.Architecture.BootFaultPolicy
import FormLang.Architecture.ServicePilotHandler

/-! Denied or faulting user accesses in either pilot paging root (tenant roots
0x103000 and 0x10d000), followed by the pilot's normalized delivery path
(`install` then the native register `save`).

Proved on actual projections:
* the access step itself (`X86.step` on `ld`/`st` whose `xlate` returns `none`)
  leaves registers, TLB, CR3, CPL, SMAP/AC/PKRU unchanged, changes memory only
  by A/D bits, and only inside the four table pages of the active tenant;
* the delivered path writes no word outside the saved frame
  `[frame false, frame false + 176)` other than the `current` job word (which it
  sets to the pilot token) and those hardware A-bit table updates;
* every word read or written by a prior successful CPL3 access (any `Walk`
  under either tenant root of the checked image) is unchanged, so the log of
  prior accesses keeps its values; the serial report prefix of earlier frames is
  unchanged by appending a fault frame.

This generic proof uses `BootInterrupt.install` with an arbitrary `Trap`
record (any vector/error/user words). `ServicePilotFaultLive` separately
connects the linked #PF stub to live slot-A prefixes, conditional on
successful hardware delivery with a supplied error word. Here `Context`
(identity hits for the stack, job and result pages) is assumed for the state in
which the access was attempted; `install` does not model the CPL switch. The
active job root/peer words are assumed as in `BootInterrupt.installed`. Live
table realization (`Live`) and PSC soundness (`PscSound`) are the walk
invariants of `BootCacheWalk.Ready`; CPL3 is not needed for the memory claims. -/
namespace FormLang.Architecture.ServicePilotDenied
open X86 X86.Ni Sys.KBootPages BootCacheLive
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt

/-- Table-word base of level `l` (3 = PML4) for a tenant. -/
def tbase (t : Tenant) (l : Nat) := (Sys.KBootPages.root t + (3-l)) * 4096

/-- The four page-table pages of a tenant. -/
def TableByte (t : Tenant) (a : Nat) : Prop :=
  Sys.KBootPages.root t * 4096 ≤ a ∧ a < (Sys.KBootPages.root t + 4) * 4096

theorem entry_table (t : Tenant) (va l : Nat) (hl : l ≤ 3) :
    TableByte t (tbase t l + idx va l) := by
  have := Nat.mod_lt (va / 2 ^ (12 + 9 * l)) (show 0 < 512 by decide)
  unfold TableByte tbase idx; omega

/-- Every present non-terminal upper entry of the checked tables links to the
next table page, whether or not it is a user entry. -/
theorem link {b : ByteArray} (cert : Sys.KBootPages.check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l i : Nat) (hl : l < 3) (hi : i < 512)
    (pr : present (m (tbase t (l+1) + i)) = true)
    (np : ¬((l+1 = 1 ∨ l+1 = 2) ∧ psBit (m (tbase t (l+1) + i)) = true)) :
    nextBase (m (tbase t (l+1) + i)) = tbase t l := by
  have h := tables t (3-(l+1)) (by omega) i hi
  rw [checked cert t (3-(l+1)) (by omega) i hi] at h
  change Same (m (tbase t (l+1) + i)) (expected t (3-(l+1)) i) at h
  rw [same_present h] at pr
  rw [same_ps h] at np
  rw [same_nb h]
  clear h tables cert
  have casesL : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases casesL with rfl | rfl | rfl
  all_goals by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
    by_cases h3 : i = 3
  all_goals cases t <;> simp_all [Sys.KBootPages.expected, tbase, Sys.KBootPages.root, present, psBit, nextBase]

theorem upd_cases (m : Nat → Nat) (a v x : Nat) : upd m a v x = m x ∨ x = a := by
  unfold upd; split
  · exact Or.inr ‹_›
  · exact Or.inl rfl

/-- Walks from a checked table base touch only that tenant's table pages. -/
theorem walk_writes {b : ByteArray} (cert : Sys.KBootPages.check b = true) (t : Tenant) (va : Nat) :
    ∀ l w u x m, l ≤ 3 → Tables b m → ∀ a,
      (walkL va l (tbase t l) w u x m).2.2 a = m a ∨ TableByte t a
  | 0, w, u, x, m, hl, tables, a => by
    rw [walkL]; split
    · rcases upd_cases m _ (setA (m (tbase t 0 + idx va 0))) a with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ entry_table t va 0 hl)
    · exact Or.inl rfl
  | l+1, w, u, x, m, hl, tables, a => by
    have ent := entry_table t va (l+1) hl
    rw [walkL]; split
    · next pr =>
      dsimp only; split
      · rcases upd_cases m _ (setA (m (tbase t (l+1) + idx va (l+1)))) a with h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ ent)
      · next np =>
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide)) pr np]
        rcases walk_writes cert t va l _ _ _ _ (by omega)
          (tables_preserved tables (sameMem_upd _ _ _ (same_setA _))) a with h | h
        · rw [h]
          rcases upd_cases m _ (setA (m (tbase t (l+1) + idx va (l+1)))) a with h | h
          · exact Or.inl h
          · exact Or.inr (h ▸ ent)
        · exact Or.inr h
    · exact Or.inl rfl


/-- PSC-started prefixes from a checked root land on that tenant's table pages. -/
theorem pre_base {b : ByteArray} (cert : Sys.KBootPages.check b = true) (t : Tenant)
    (va k : Nat) : ∀ l w u x m p, l ≤ 3 → Tables b m →
      pre m va k l (tbase t l) w u x = some p → p.1 = tbase t k
  | 0, w, u, x, m, p, _, _, hit => by
    rw [pre] at hit
    split at hit
    · next eq => subst eq; simp only [Option.some.injEq] at hit; subst hit; rfl
    · cases hit
  | l+1, w, u, x, m, p, hl, tables, hit => by
    rw [pre] at hit
    split at hit
    · next eq => subst eq; simp only [Option.some.injEq] at hit; subst hit; rfl
    · dsimp only at hit
      split at hit
      · next c =>
        have pr : present (m (tbase t (l+1) + idx va (l+1))) = true := by
          revert c; cases present (m (tbase t (l+1) + idx va (l+1))) <;> simp
        have np : ¬((l+1 = 1 ∨ l+1 = 2) ∧
            psBit (m (tbase t (l+1) + idx va (l+1))) = true) := by
          rintro ⟨h1, h2⟩; simp [h2] at c; omega
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide)) pr np]
          at hit
        exact pre_base cert t va k l _ _ _ m p (by omega) tables hit
      · cases hit

theorem cert_check {b : ByteArray} (h : accept b = true) : Sys.KBootPages.check b = true := by
  simp only [accept, Bool.and_eq_true] at h; exact h.1

/-- The hardware walk, from any sound PSC start, writes only active table pages. -/
theorem walkFrom_writes {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (va a : Nat) :
    (walkFrom s va).2.2 a = s.mem a ∨ TableByte t a := by
  have cert := cert_check live.certified
  have r3 : X86.root s = tbase t 3 := by rw [live.activeRoot]; simp [tbase]
  have viaPsc : ∀ k p, k ≤ 2 → s.psc (pcid s) k (pkey va k) = some p →
      (walkL va k p.1 p.2.1 p.2.2.1 p.2.2.2 s.mem).2.2 a = s.mem a ∨ TableByte t a := by
    intro k p hk h
    have pr := psc va k p hk h
    rw [r3] at pr
    rw [pre_base cert t va k 3 _ _ _ _ p (by decide) live.tables pr]
    exact walk_writes cert t va k _ _ _ _ (by omega) live.tables a
  cases h0 : s.psc (pcid s) 0 (pkey va 0) with
  | some p => simpa only [walkFrom, X86.start, h0] using viaPsc 0 p (by decide) h0
  | none =>
    cases h1 : s.psc (pcid s) 1 (pkey va 1) with
    | some p => simpa only [walkFrom, X86.start, h0, h1] using viaPsc 1 p (by decide) h1
    | none =>
      cases h2 : s.psc (pcid s) 2 (pkey va 2) with
      | some p => simpa only [walkFrom, X86.start, h0, h1, h2] using viaPsc 2 p (by decide) h2
      | none =>
        simpa only [walkFrom, X86.start, h0, h1, h2, r3] using
          walk_writes cert t va 3 true true false s.mem (by decide) live.tables a

/-- A denied or faulting translation keeps the TLB and writes only table pages. -/
theorem xlate_denied {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) {va : Nat} {wr : Bool}
    (deny : (xlate s va wr).1 = none) :
    (xlate s va wr).2.1 = s.tlb ∧ ∀ a, (xlate s va wr).2.2.2 a = s.mem a ∨ TableByte t a := by
  have ww := walkFrom_writes live psc va
  by_cases hk : KBASE ≤ va
  · simp [xlate, hk]
  by_cases hh : hitOk s va wr = true
  · simp [xlate, hk, hh]
  rw [show xlate s va wr = xmiss s va wr by simp [xlate, hk, hh]] at deny ⊢
  unfold xmiss at deny ⊢
  generalize walkFrom s va = r at ww deny ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ⟨rfl, ww⟩
  · dsimp only at deny ⊢
    split
    · next ok => simp [ok] at deny
    · exact ⟨rfl, ww⟩

/-- The address register and direction of a user data access. -/
def target : Insn → Option (Nat × Bool)
  | .ld _ ra => some (ra, false)
  | .st ra _ => some (ra, true)
  | _ => none

/-- The access step itself, on the actual `X86.step` projection. -/
theorem denied_step {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s (s.reg ra) wr).1 = none) :
    let s' := (step op s).1
    s'.reg = s.reg ∧ s'.tlb = s.tlb ∧ s'.cr3 = s.cr3 ∧ s'.cpl = s.cpl ∧
      s'.smap = s.smap ∧ s'.ac = s.ac ∧ s'.pkru = s.pkru ∧
      SameMem s'.mem s.mem ∧ ∀ a, s'.mem a = s.mem a ∨ TableByte t a := by
  have xd := xlate_denied live psc deny
  have sm := xlate_same s (s.reg ra) wr
  cases op <;> simp only [target, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at acc
  all_goals obtain ⟨rfl, rfl⟩ := acc
  all_goals simp only [step]
  all_goals generalize xlate s _ _ = r at xd sm deny ⊢
  all_goals rcases r with ⟨_ | pa, tlb, c, m⟩
  all_goals (try cases deny)
  all_goals exact ⟨rfl, xd.1, rfl, rfl, rfl, rfl, rfl, sm, xd.2⟩


/-! ## Delivery through the pilot interrupt path -/

open BootWrapped in
/-- The user access attempt as an `XSt` step. -/
def access (s : XSt) (op : Insn) : XSt := { s with m := (step op s.m).1 }

/-- Attempt, then the pilot's normalized delivery (`install`) and register save. -/
def delivered (s : XSt) (op : Insn) (tr : Trap) : XSt :=
  save (install (access s op) false tr)

/-- Everything a delivered denial may write: the A/D bits of the active tenant's
table pages, the `current` job word and the saved frame. -/
def Writable (t : Tenant) (a : Nat) : Prop :=
  TableByte t a ∨ a = current ∨ (frame false ≤ a ∧ a < frame false + 176)

theorem frame_val : frame false = 0x10cf50 := by decide

/-- `install` writes only `current` and the hardware frame words. -/
theorem install_mem (s : XSt) (tr : Trap) : ∀ a, ¬ a = current →
    (a < frame false ∨ frame false + 176 ≤ a) → (install s false tr).m.mem a = s.m.mem a := by
  intro a nc lo
  rw [frame_val] at lo
  simp only [install, frame_val]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- Main theorem. For every denied/faulting CPL3 data access (`ld` or `st`)
in either tenant root, the delivered path reaches `Saved` and every word outside
the frame, `current` and the active table pages is unchanged. Table pages change
only in A/D bits (`SameMem`). -/
theorem delivered_writes {b : ByteArray} {t : Tenant} {s : XSt}
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap) :
    Saved (install (access s op) false tr) (delivered s op tr) false ∧
      (delivered s op tr).m.mem current = token false ∧
      SameMem (access s op).m.mem s.m.mem ∧
      ∀ a, ¬ Writable t a → (delivered s op tr).m.mem a = s.m.mem a := by
  obtain ⟨_, tl, c3, cp, sm, ac, pk, same, w⟩ := denied_step live psc acc deny
  have st : Low.Stable s (access s op) := ⟨tl, c3, cp, sm, ac, pk⟩
  have ctx1 : Context (access s op) false :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have keep (a) (h : ¬TableByte t a) : (access s op).m.mem a = s.m.mem a :=
    (w a).resolve_right h
  have n8 : ¬TableByte t (token false + 8) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have n16 : ¬TableByte t (token false + 16) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have root1 : (access s op).m.mem (token false+8) = (access s op).m.cr3 := by
    rw [keep _ n8]; exact root.trans c3.symm
  have peer1 : (access s op).m.mem (token false+16) = token true := by
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -, -⟩ := installed ctx1 root1 peer1 tr
  have saved := save_correct inc
  unfold delivered
  have mx := install_mem (access s op) tr
  generalize hx : install (access s op) false tr = x at inc saved mx ⊢
  have sp : (cld x).r RSP = frame false + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack false = 0x10cf48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, frame_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, frame_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  refine ⟨saved, saved.active, same, ?_⟩
  intro a na
  simp only [Writable, not_or, not_and, Nat.not_lt] at na
  obtain ⟨nt, nc, nf⟩ := na
  have outside : a < frame false + 120 - 120 ∨ frame false + 120 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (by have := nf h; omega)
    · exact Or.inl (by omega)
  have lo : a < frame false ∨ frame false + 176 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (nf h)
    · exact Or.inl (by omega)
  unfold save
  rw [rest a outside]
  exact (mx a nc lo).trans (keep a nt)

/-- Words of prior successful accesses: every byte reachable by a checked CPL3
walk under either tenant root is outside everything the denial path writes. -/
theorem walk_not_writable {b : ByteArray} (cert : accept b = true) (t t' : Tenant)
    {k : Access} {v p : Nat} (w : Walk b (Sys.KBootPages.root t') k v p) :
    ¬ Writable t p := by
  have c := confinement (cert_check cert) t' k v p w
  unfold Writable TableByte
  rw [frame_val]
  cases t <;> cases t' <;> simp [privateByte, Sys.KBootPages.root, current] at c ⊢ <;> omega

theorem prior_unchanged {b : ByteArray} {t : Tenant} {s : XSt}
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap)
    {t' : Tenant} {k : Access} {v p : Nat} (w : Walk b (Sys.KBootPages.root t') k v p) :
    (delivered s op tr).m.mem p = s.m.mem p :=
  (delivered_writes live psc acc deny ctx root peer tr).2.2.2 p
    (walk_not_writable live.certified t t' w)

/-- The log of prior successful accesses (any checked walks, either root) reads
back exactly the same words after the denied attempt and its delivery. -/
theorem prefix_unchanged {b : ByteArray} {t : Tenant} {s : XSt}
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (delivered s op tr).m.mem = log.map s.m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact prior_unchanged live psc acc deny ctx root peer tr w

/-- Successful misses from any `Ready` state (either tenant) are such walks. -/
theorem miss_walk {b : ByteArray} {t' : Tenant} {r : MSt} (h : BootCacheWalk.Ready b t' r)
    {va p : Nat} {wr : Bool} (ok : (xmiss r va wr).1 = some p) :
    ∃ k v, Walk b (Sys.KBootPages.root t') k v p :=
  ⟨_, va, BootCacheWalk.xmiss_walk h.live h.psc h.user va wr p ok⟩

/-! ## Reported prefix -/

open BootFaultPolicy in
theorem project_append (pre post : List Backend.X64.Receipt.Frame)
    (h : ∀ f ∈ pre, ¬ malformed f) :
    project (pre ++ post) = ((project pre).1 ++ (project post).1, (project post).2) := by
  induction pre with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.cons_append, project]
    by_cases s : silent f
    · simp [s, ih h.2]
    · simp [s, h.1, ih h.2]

open BootFaultPolicy in
/-- A fault frame after well-formed earlier frames keeps their rows and appends
the abort row for its slot. -/
theorem fault_rows (pre post : List Backend.X64.Receipt.Frame) {f : Backend.X64.Receipt.Frame}
    (h : ∀ g ∈ pre, ¬ malformed g) (s : ¬ silent f) (e : f.vector ≠ 129) :
    (project (pre ++ f :: post)).1 = (project pre).1 ++ (f.slot, none) :: (project post).1 := by
  rw [project_append pre _ h]
  simp at e
  simp [project, s, malformed, e, report]

end FormLang.Architecture.ServicePilotDenied
