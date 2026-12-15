import FormLang.Architecture.ServicePilotRecurring
import FormLang.Architecture.ServicePilotResetHits

/-! The first arena wipe, before recurring normal calls. The ELF contributes a
nonzero header, not a clean arena. Only `boot` selects vector 129.
`loaded_boot` starts directly from PT_LOAD. Project a cold CPL0 supervisor with tenant A's CR3, then model
write-translation fills, retaining their A/D updates. The fills are not extra
pilot instructions. As in `initial_reset`, setup (including the B token store)
is projected and instruction fetch is sequential. This is not execution of
firmware, the reset RET, the two probes or asynchronous events. -/
namespace FormLang.Architecture.ServicePilotInitialArena
open Backend.X64 Backend.X64.Scrub
open Dispatch.Low (Hit)
open BootByteWalk (Bytes word)
open ServicePilotLoadedRequest (initial)
open ServicePilotLoadedRun (load loadedSt)
open ServicePilotWitnessElf (pilot pilotView pilot_pages)
open ServicePilotKeptMasked (Masked tableByte_masked)
open ServicePilotIretReady (view_off)
open ServicePilotRecurring (Live counter)
open ServicePilotReset (initialArgs initialCall initialCheck initial_reset)
open ServicePilotResetHits (fills fills_hit fills_preserved Preserved)
open ServicePilotRestoreRaw (raw)

theorem header (ram : Bytes) : word (load pilot ram) 0x107000 = 0x201080 := by
  rw [ServicePilotLoadedRun.cold ServicePilotLoadedRun.pilot_segments ram _ (by decide) (by decide)]
  simp only [BootCacheWalk.byteImageMem, pilotView.le]
  decide +kernel

private theorem start : initialCheck pilot := by
  simp only [initialCheck, pilotView.extract]
  decide +kernel

/-- The frame supervisor normalizes just the table pages of the raw image.
No cache contents, root register or privilege level are required of `x`. -/
private def project (M : Nat → Nat) (x : XSt) : XSt :=
  { x with m := { ServicePilotFrameMachine.supervisor M with
    reg := x.m.reg, cr3 := Sys.KBootPages.jobCR3 pilot .a, cpl := 0 } }

def cold (ram : Bytes) (x : XSt) := project (initial ram x).m.mem x

/-- The six saves and the CALL word straddle a page boundary. -/
def pages := [X86.vpn 0x107000, X86.vpn 0x108000, X86.vpn 0x11afe8, X86.vpn 0x11b018]

def prime (ram : Bytes) (x : XSt) := fills (cold ram x) pages

def loadedPrime (ram : Bytes) (x : XSt) := fills (project (loadedSt pilot x ram).m.mem x) pages

private structure Hits (s : XSt) : Prop where
  data : ∀ i, i < 1024 → Hit s.m (0x107000 + 8*i) true
  slots : ∀ a, 0x11afe8 ≤ a → a ≤ 0x11b018 → ∀ w, Hit s.m a w

private theorem prepared {ram : Bytes} {M : Nat → Nat} (x : XSt)
    (km : ServicePilotKeptMasked.KeptMasked M ram) :
    Preserved pilot (project M x) (fills (project M x) pages) ∧ Hits (fills (project M x) pages) := by
  have live : BootCacheLive.Live pilot .a (project M x).m :=
    BootCacheLive.live_of_job pilot_pages (ServicePilotIretReady.view_tables km) rfl
  have psc : BootCacheLive.PscSound (project M x).m := BootCacheLive.pscSound_cold (fun _ _ => rfl)
  refine ⟨fills_preserved live psc pages, ?_, ?_⟩
  · intro i hi
    refine fills_hit live psc rfl pages (by omega) true (.inl ?_)
    simp only [pages, List.mem_cons, List.not_mem_nil, or_false, X86.vpn]
    omega
  · intro a lo hi w
    refine fills_hit live psc rfl pages (by omega) w (.inl ?_)
    simp only [pages, List.mem_cons, List.not_mem_nil, or_false, X86.vpn]
    omega

/-- Keep the actual `initial_reset` endpoint, including its pending RET. -/
structure Reset (ram : Bytes) (x out : XSt) : Prop where
  header : (prime ram x).m.mem 0x107000 = 0x201080
  sites : initialCheck pilot
  target : 0x1003a7 + Sys.KBootPages.le (pilot.extract 0x1383 0x13a7) 32 4 = 0x1006c0
  linked : encodeAll reset = .ok (pilot.extract 0x16c0 0x1724)
  steps : XSteps reset 0 (initialCall (prime ram x)) 28 out 11283
  ret : fetchX reset 28 = some .ret
  sp : out.r RSP = 0x11b018
  address : out.m.mem (out.r RSP) = 0x1003a7
  tokenB : out.m.mem 0x113000 = 0
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Low.byte out a = 0
  upper : ∀ a, 0x11b020 ≤ a → out.m.mem a = (prime ram x).m.mem a

structure ResetAt (s out : XSt) : Prop where
  header : s.m.mem 0x107000 = 0x201080
  sites : initialCheck pilot
  target : 0x1003a7 + Sys.KBootPages.le (pilot.extract 0x1383 0x13a7) 32 4 = 0x1006c0
  linked : encodeAll reset = .ok (pilot.extract 0x16c0 0x1724)
  steps : XSteps reset 0 (initialCall s) 28 out 11283
  ret : fetchX reset 28 = some .ret
  sp : out.r RSP = 0x11b018
  address : out.m.mem (out.r RSP) = 0x1003a7
  tokenB : out.m.mem 0x113000 = 0
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Low.byte out a = 0
  upper : ∀ a, 0x11b020 ≤ a → out.m.mem a = s.m.mem a

abbrev LoadedReset (ram : Bytes) (x out : XSt) := ResetAt (loadedPrime ram x) out

/-- Recover the frame below the saves for this same execution, not a second
reset. Exclude both the projected B token store and the wiped interval. -/
private theorem frame {s out : XSt} (h : Hits s)
    (run : XSteps reset 0 (initialCall s) 28 out 11283) :
    ∀ a, a < 0x11afe8 → a ≠ 0x113000 → (a < 0x107000 ∨ 0x109000 ≤ a) →
      out.m.mem a = s.m.mem a := by
  obtain ⟨ptr,regs,_,mem,stable⟩ := BootCallSite.call_step (initialArgs s) 0x1003a7
    (h.slots 0x11b018 (by decide) (by decide) true)
  have c : Low.StackCall 0x11b018 .a (initialCall s) := by
    refine ⟨(regs 7 (by decide)).trans rfl, (regs 6 (by decide)).trans rfl, ptr, ?_, ?_⟩
    · intro i hi
      apply stable.hit
      rw [show 8*(Low.first .a+i) = 0x107000+8*i by rw [Nat.mul_add]; rfl]
      exact h.data i hi
    · exact fun a lo hi w => stable.hit (h.slots a lo (Nat.le_of_lt hi) w)
  obtain ⟨_,run',ret,r⟩ := Low.wrapped_at c (by decide) (by decide)
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  change (initialCall s).m.mem = X86.upd (X86.upd s.m.mem 0x113000 0) 0x11b018 0x1003a7 at mem
  have base : Low.first .a = 0x107000/8 := rfl
  intro a ha ne away
  rw [r.frame a (.inl ha) (by intro i hi; omega), mem, X86.upd, ite_eq_right (by omega),
    X86.upd, ite_eq_right ne]

structure Clean (ram : Bytes) (y : XSt) : Prop where
  live : Live y
  zero : counter y = 0
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Low.byte y a = 0
  text : ∀ a, 0x200000 ≤ a → a < 0x2001a2 → y.m.mem a = word (load pilot ram) a

structure CleanAt (ram : Bytes) (v : Nat) (y : XSt) : Prop where
  source : ServicePilotFrameMachine.Source pilot y
  peer : y.m.mem (BootPair.token false + 16) = BootPair.token true
  vector : y.m.mem 0x117000 = v
  zero : counter y = 0
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Low.byte y a = 0
  text : ∀ a, 0x200000 ≤ a → a < 0x2001a2 → y.m.mem a = word (load pilot ram) a

abbrev LoadedClean (ram : Bytes) (y : XSt) := CleanAt ram 0 y

private theorem bss_zero (ram : Bytes) (a k : Nat) (lo : 0x117000 ≤ a) (hi : a+k ≤ 0x11c600) :
    BootByteWalk.readLE (load pilot ram) a k = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have bss : load pilot ram a = 0 := by
      simp only [load,ServicePilotLoadedRun.pilot_segments,ServicePilotLoadedRun.layout,
        List.foldl_cons,List.foldl_nil,ServicePilotLoadedRun.installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [BootByteWalk.readLE,bss,ih _ (by omega) (by omega)]; rfl

private theorem resetAt (ram : Bytes) (x : XSt) (M : Nat → Nat)
    (km : ServicePilotKeptMasked.KeptMasked M ram)
    (same : ∀ a, a ≠ 0x117000 → M a = word (load pilot ram) a) :
    ∃ out, ResetAt (fills (project M x) pages) out ∧ CleanAt ram (M 0x117000) (raw out M) := by
  obtain ⟨p,h⟩ := prepared x km
  obtain ⟨target,enc,out,run,ret,sp,addr,tokenB,arena,upper⟩ :=
    initial_reset ServicePilotResetHits.pilot_checks.2.1 start _ h.data h.slots
  have hdr : (fills (project M x) pages).m.mem 0x107000 = M 0x107000 := p.data 0x107000 (by decide) (by decide)
  have back := frame h run
  have tables : BootCacheLive.Tables pilot out.m.mem := by
    apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ht
    have m := tableByte_masked ht
    unfold Masked at m
    exact back a (by omega) (by omega) (by omega)
  have transfer (a : Nat) (off : ¬ Masked a) (eq : out.m.mem a = (fills (project M x) pages).m.mem a) :
      (raw out M).m.mem a = M a :=
    (ServicePilotRestoreRaw.off _ _ off).trans (eq.trans
      ((p.off a (fun _ ht => off (tableByte_masked ht))).trans (view_off off)))
  have keep (a : Nat) (control : 0x109000 ≤ a ∧ a < 0x10d000 ∨ 0x117000 ≤ a ∧ a < 0x117020) :=
    transfer a (by unfold Masked; omega) (back a (by omega) (by omega) (by omega))
  have root := ServicePilotLoadedRun.cold ServicePilotLoadedRun.pilot_segments ram
    (BootPair.token false + 8) (by decide) (by decide)
  have zero : word (load pilot ram) 0x117018 = 0 := bss_zero ram 0x117018 8 (by decide) (by decide)
  refine ⟨out, ⟨(hdr.trans (view_off (M := M) (a := 0x107000) (by decide))).trans ((same 0x107000 (by decide)).trans (header ram)), start, target, enc, run,
    ret, sp, addr, tokenB, arena, upper⟩,
    ⟨⟨ServicePilotRestoreRaw.byteTables tables M, (keep (BootPair.token false + 8) (by decide)).trans
      ((same (BootPair.token false + 8) (by decide)).trans (root.trans (ServicePilotIretLink.record_root pilot)))⟩,
      (keep (BootPair.token false + 16) (by decide)).trans ((same (BootPair.token false + 16) (by decide)).trans (ServicePilotCallerReady.peer_loaded ram)),
      keep 0x117000 (by decide), (keep 0x117018 (by decide)).trans ((same 0x117018 (by decide)).trans zero), ?_, ?_⟩⟩
  · intro a lo hi
    exact (ServicePilotRestoreRaw.private_byte out M a (.inl ⟨lo,hi⟩)).trans (arena a lo hi)
  · intro a lo hi
    exact (transfer a (by unfold Masked; omega) (upper a (by omega))).trans (same a (by omega))

private theorem staged {ram : Bytes} {x : XSt} {M : Nat → Nat}
    (h : ∃ out, ResetAt (prime ram x) out ∧ CleanAt ram 129 (raw out M)) :
    ∃ out, Reset ram x out ∧ Clean ram (raw out M) := by
  obtain ⟨out,r,c⟩ := h
  exact ⟨out, ⟨r.header,r.sites,r.target,r.linked,r.steps,r.ret,r.sp,r.address,r.tokenB,r.arena,r.upper⟩,
    ⟨⟨c.source,c.peer,c.vector⟩,c.zero,c.arena,c.text⟩⟩

/-- At the raw interface the A/D bits come from the execution. No fresh load
or cleanup writes are used to establish the first normal caller's state. -/
theorem boot (ram : Bytes) (x : XSt) :
    ∃ out, Reset ram x out ∧ Clean ram (raw out (initial ram x).m.mem) := by
  have same (a : Nat) (ne : a ≠ 0x117000) :
      (initial ram x).m.mem a = word (load pilot ram) a := ite_eq_right ne
  have km : ServicePilotKeptMasked.KeptMasked (initial ram x).m.mem ram :=
    ServicePilotKeptMasked.keptM_upd (ram := ram) (ServicePilotKeptMasked.KeepsM.refl _)
      (a := 0x117000) (by unfold ServicePilotFrameBLoad.Guard; decide) 129
  have before := resetAt ram x (initial ram x).m.mem km same
  have v : (initial ram x).m.mem 0x117000 = 129 := rfl
  rw [v] at before
  exact staged before

/-- The probe path retains the loader's zero vector through the first wipe. -/
theorem loaded_boot (ram : Bytes) (x : XSt) :
    ∃ out, LoadedReset ram x out ∧ LoadedClean ram (raw out (loadedSt pilot x ram).m.mem) := by
  have h := resetAt ram x (word (load pilot ram)) (ServicePilotKeptMasked.KeepsM.refl _) (fun _ _ => rfl)
  have vector : word (load pilot ram) 0x117000 = 0 := bss_zero ram 0x117000 8 (by decide) (by decide)
  rw [vector] at h
  exact h

#print axioms loaded_boot
#print axioms header
#print axioms boot

end FormLang.Architecture.ServicePilotInitialArena
