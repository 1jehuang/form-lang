import FormLang.Architecture.ServicePilotRecurring
import FormLang.Architecture.ServicePilotResetHits

/-! The first arena wipe, before recurring normal calls. The ELF contributes a
nonzero header, not a clean arena. Select vector 129 with `initial`'s explicit
trusted store. Project a cold CPL0 supervisor with tenant A's CR3, then model
write-translation fills, retaining their A/D updates. The fills are not extra
pilot instructions. As in `initial_reset`, setup (including the B token store)
is projected and instruction fetch is sequential. This is not execution of
firmware, the reset RET, the two probes or asynchronous events. -/
namespace FormLang.Architecture.ServicePilotInitialArena
open Backend.X64 Backend.X64.Scrub
open Dispatch.Low (Hit)
open BootByteWalk (Bytes word)
open ServicePilotLoadedRequest (initial)
open ServicePilotLoadedRun (load)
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
def cold (ram : Bytes) (x : XSt) : XSt :=
  { x with m := { ServicePilotFrameMachine.supervisor (initial ram x).m.mem with
    reg := x.m.reg, cr3 := Sys.KBootPages.jobCR3 pilot .a, cpl := 0 } }

/-- The six saves and the CALL word straddle a page boundary. -/
def pages := [X86.vpn 0x107000, X86.vpn 0x108000, X86.vpn 0x11afe8, X86.vpn 0x11b018]

def prime (ram : Bytes) (x : XSt) := fills (cold ram x) pages

private structure Hits (s : XSt) : Prop where
  data : ∀ i, i < 1024 → Hit s.m (0x107000 + 8*i) true
  slots : ∀ a, 0x11afe8 ≤ a → a ≤ 0x11b018 → ∀ w, Hit s.m a w

private theorem prepared (ram : Bytes) (x : XSt) :
    Preserved pilot (cold ram x) (prime ram x) ∧ Hits (prime ram x) := by
  have live : BootCacheLive.Live pilot .a (cold ram x).m := by
    refine BootCacheLive.live_of_job pilot_pages ?_ rfl
    exact ServicePilotIretReady.view_tables (ServicePilotKeptMasked.keptM_upd
      (ram := ram) (ServicePilotKeptMasked.KeepsM.refl _) (a := 0x117000)
      (by unfold ServicePilotFrameBLoad.Guard; decide) 129)
  have psc : BootCacheLive.PscSound (cold ram x).m := BootCacheLive.pscSound_cold (fun _ _ => rfl)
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

/-- At the raw interface the A/D bits come from the execution. No fresh load
or cleanup writes are used to establish the first normal caller's state. -/
theorem boot (ram : Bytes) (x : XSt) :
    ∃ out, Reset ram x out ∧ Clean ram (raw out (initial ram x).m.mem) := by
  obtain ⟨p,h⟩ := prepared ram x
  obtain ⟨target,enc,out,run,ret,sp,addr,tokenB,arena,upper⟩ :=
    initial_reset ServicePilotResetHits.pilot_checks.2.1 start _ h.data h.slots
  have hdr := p.data 0x107000 (by decide) (by decide)
  have back := frame h run
  have tables : BootCacheLive.Tables pilot out.m.mem := by
    apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ht
    have m := tableByte_masked ht
    unfold Masked at m
    exact back a (by omega) (by omega) (by omega)
  have transfer (a : Nat) (off : ¬ Masked a) (eq : out.m.mem a = (prime ram x).m.mem a) :
      (raw out (initial ram x).m.mem).m.mem a = (initial ram x).m.mem a :=
    (ServicePilotRestoreRaw.off _ _ off).trans (eq.trans
      ((p.off a (fun _ ht => off (tableByte_masked ht))).trans (view_off off)))
  have keep (a : Nat) (control : 0x109000 ≤ a ∧ a < 0x10d000 ∨ 0x117000 ≤ a ∧ a < 0x117020) :=
    transfer a (by unfold Masked; omega) (back a (by omega) (by omega) (by omega))
  obtain ⟨orig,zero⟩ := ServicePilotRecurring.boot ram x
  refine ⟨out, ⟨hdr.trans (header ram), start, target, enc, run, ret, sp, addr, tokenB, arena, upper⟩,
    ⟨⟨⟨ServicePilotRestoreRaw.byteTables tables _, (keep _ (by decide)).trans orig.source.root⟩,
      (keep _ (by decide)).trans orig.peer, (keep _ (by decide)).trans orig.vector⟩,
      (keep _ (by decide)).trans zero, ?_, ?_⟩⟩
  · intro a lo hi
    exact (ServicePilotRestoreRaw.private_byte out _ a (.inl ⟨lo,hi⟩)).trans (arena a lo hi)
  · intro a lo hi
    exact (transfer a (by unfold Masked; omega) (upper a (by omega))).trans (ite_eq_right (by omega))

#print axioms header
#print axioms boot

end FormLang.Architecture.ServicePilotInitialArena
