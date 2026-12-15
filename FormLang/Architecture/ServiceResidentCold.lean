import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentPagesLoad
import FormLang.Architecture.ServicePilotInitialArena

/-! Cold resident scrub from decoded PT_LOAD. Supervisor setup and the initial
CALL are projected. The instruction count ends before RET. `leave` projects
its return word and stack adjustment, then `raw` restores physical indexing
without discarding the translation fills' A/D updates. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Cold
open Backend.X64 Backend.X64.Scrub
open Dispatch.Low (Hit)
open BootByteWalk (Bytes word readLE)
open ServicePilotLoadedRun (load loadedSt installed)
open ServicePilotKeptMasked (Masked tableByte_masked)
open ServicePilotIretReady (view view_off)
open ServicePilotRecurring (counter)
open ServicePilotReset (initialArgs initialCall initialCheck initial_reset)
open ServicePilotResetHits (fills fills_hit fills_preserved Preserved)
open ServicePilotRestoreRaw (raw)
open ServicePilotInitialArena (pages)
open ServicePilotReturn (leave)

private theorem start : initialCheck resident := by
  have h := (ServiceResidentImage.parts resident_image).2.2.1
  simp only [ServiceResidentImage.startup, Bool.and_eq_true] at h
  exact h.2

private def project (M : Nat → Nat) (x : XSt) : XSt :=
  { x with m := { ServicePilotFrameMachine.supervisor M with
    reg := x.m.reg, cr3 := Sys.KBootPages.jobCR3 resident .a, cpl := 0 } }

def prime (ram : Bytes) (x : XSt) := fills (project (loadedSt resident x ram).m.mem x) pages

private structure Hits (s : XSt) : Prop where
  data : ∀ i, i < 1024 → Hit s.m (0x107000 + 8*i) true
  slots : ∀ a, 0x11afe8 ≤ a → a ≤ 0x11b018 → ∀ w, Hit s.m a w

private theorem prepared (ram : Bytes) (x : XSt) :
    Preserved resident (project (loadedSt resident x ram).m.mem x) (prime ram x) ∧ Hits (prime ram x) := by
  let M := (loadedSt resident x ram).m.mem
  have tables : BootCacheLive.Tables resident (view M) := by
    intro t l hl i hi
    have m : Masked ((Sys.KBootPages.root t + l) * 4096 + i) := by
      unfold Masked; cases t <;> simp only [Sys.KBootPages.root] <;> omega
    rw [view, ite_eq_left m, BootCacheWalk.tableWordView_interprets M t l hl i hi]
    exact (ServiceResidentPages.source resident_pages x ram).entries t l hl i hi
  have live : BootCacheLive.Live resident .a (project M x).m :=
    BootCacheLive.live_of_job (ServiceResidentPages.checked resident_pages).2.1 tables rfl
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

private theorem bss {b : ByteArray} (h : ServiceResidentImage.check b) (ram : Bytes) (a k : Nat) (lo : 0x117000 ≤ a)
    (hi : a+k ≤ 0x117020) : readLE (load b ram) a k = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have l := (ServiceResidentImage.parts h).2.1
    simp only [ServiceResidentImage.layout,decide_eq_true_eq] at l
    have clear : load b ram a = 0 := by
      simp only [load,(ServiceResidentPages.decoded (ServiceResidentImage.parts h).1).1,
        List.foldl_cons,List.foldl_nil,installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [readLE,clear,ih _ (by omega) (by omega)]
    rfl

structure Reset (ram : Bytes) (x w : XSt) : Prop where
  execution : ∃ out, XSteps reset 0 (initialCall (prime ram x)) 28 out 11283 ∧
    fetchX reset 28 = some .ret ∧ (leave out).1 = 0x1003a7 ∧
    w = raw (leave out).2 (loadedSt resident x ram).m.mem
  target : 0x1003a7 + Sys.KBootPages.le (resident.extract 0x1383 0x13a7) 32 4 = 0x1006c0
  linked : encodeAll reset = .ok (resident.extract 0x16c0 0x1724)
  sp : w.r RSP = 0x11b020
  source : ServicePilotFrameMachine.Source resident w
  peer : w.m.mem (BootPair.token false + 16) = BootPair.token true
  idle : w.m.mem 0x113000 = 0
  vector : w.m.mem 0x117000 = 0
  zero : counter w = 0
  high : ∀ a, 0x11b020 ≤ a → w.m.mem a = word (load resident ram) a
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Low.byte w a = 0

theorem boot (ram : Bytes) (x : XSt) : ∃ w, Reset ram x w := by
  let M := (loadedSt resident x ram).m.mem
  obtain ⟨p,h⟩ := prepared ram x
  obtain ⟨target,enc,out,run,ret,sp,addr,tokenB,arena,upper⟩ :=
    initial_reset resident_checks.reset start _ h.data h.slots
  have back := frame h run
  have tables : BootCacheLive.Tables resident out.m.mem := by
    apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ht
    have m := tableByte_masked ht
    unfold Masked at m
    exact back a (by omega) (by omega) (by omega)
  let w := raw (leave out).2 M
  have transfer (a : Nat) (off : ¬ Masked a) (eq : out.m.mem a = (prime ram x).m.mem a) :
      w.m.mem a = M a :=
    (ServicePilotRestoreRaw.off (leave out).2 M off).trans (eq.trans
      ((p.off a (fun _ ht => off (tableByte_masked ht))).trans (view_off off)))
  have keep (a : Nat) (control : 0x109000 ≤ a ∧ a < 0x10d000 ∨ 0x117000 ≤ a ∧ a < 0x117020) :=
    transfer a (by unfold Masked; omega) (back a (by omega) (by omega) (by omega))
  refine ⟨w, ⟨⟨out,run,ret,addr,rfl⟩,target,enc,?_,
    ⟨ServicePilotRestoreRaw.byteTables (out := (leave out).2) tables M,
      (keep _ (by decide)).trans (ServiceResidentPages.source resident_pages x ram).root⟩,
    (keep _ (by decide)).trans (ServiceResidentPages.peer_word resident_pages x ram),
    (ServicePilotRestoreRaw.off (leave out).2 M (a := 0x113000) (by decide)).trans tokenB,
    (keep 0x117000 (by decide)).trans (bss resident_image ram 0x117000 8 (by decide) (by decide)),
    (keep 0x117018 (by decide)).trans (bss resident_image ram 0x117018 8 (by decide) (by decide)),
    fun a lo => transfer a (by unfold Masked; omega) (upper a lo), ?_⟩⟩
  · change out.r RSP + 8 = _
    rw [sp]
  · intro a lo hi
    exact (ServicePilotRestoreRaw.private_byte (leave out).2 M a (.inl ⟨lo,hi⟩)).trans (arena a lo hi)

#print axioms boot
end FormLang.Architecture.ServiceResidentWitnessElf.Cold
