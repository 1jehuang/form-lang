import FormLang.Architecture.ServicePilotOnly
import FormLang.Architecture.ServicePilotTenantBPublish
import FormLang.Backend.X64ShippedAccept

/-! Non-vacuity of `ServicePilotOnly.check` and tenant B `Ready` from pilot-only checks.

(1) `witness`: a sparse 0x18000-byte image holding exactly the bytes of the
real `pilot.elf` (`~/.jcode/scratch/mail-boot.EnIOw71H/pilot.elf`, 106192 bytes)
that `ServicePilotOnly.check` reads, zero elsewhere:
`0x1310..0x1383` (PublishB call site, resume setup, restore bytes),
`0x140f..0x1506` (Enter), the first 40 bytes of the 8 page tables
(frames 259..262, 269..272; entries 5..511 must be zero and are zero in
the pilot) and the two job CR3 words (`0xa008`, `0x14008`).
`witness_check : ServicePilotOnly.check witness = true` is kernel-checked
(`decide +kernel` over `X64ShippedAccept.View`), so the pilot-only premises are
satisfiable. `ServicePilotWitnessElf.witness_agrees` proves `witness` agrees on these ranges
with the embedded full `pilot.elf`, and `ServicePilotWitnessElf.pilot_check`
checks the real image directly. Equality of the embedded bytes with a fresh
build rests on the recorded SHA-256.

(2) Tenant B from `ServicePilotOnly.check` with no `ServiceCapstone` and no
`PairedImage.accept`:
* `path_rawB`/`path_readyB`: the B path (`pathB`) via `ServicePilotOnly.sites`.
* `ready_entry`: the `ServicePilotTenantBPublish.ready_entry` conclusion for
  any raw memory `raw` and RAX `rax`.
* `ready_published`: the `ServicePilotPublishB.ready_published` conclusion,
  RAX read by the pilot call-site semantics on a state `z`.

Remaining explicit loader/run premises (formerly derived from
`ServiceLoaded.Result` under `ServiceCapstone.check`):
* `LoadedB b raw`: `raw` agrees with `byteImageMem b` on every table cell and on
  the B record word `token true + 8` (`loadedB_cold`: the cold image does);
* frame slots: `raw (frame true + 8*17) = 0x200002`, `raw (frame true + 8*18) % 4 = 3`;
* RAX: `rax = token true` (`ready_entry`), or for `ready_published` the
  publish premises `Low.Hit z.m (8*result) false` and `z.m.mem (8*result) = token true`.
No theorem here derives these from a pilot run. -/
namespace FormLang.Architecture.ServicePilotOnlyB
open Backend.X64 X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotFrame ServicePilotIretLink ServicePilotTableBridge ServicePilotGprRestore
  ServicePilotTenantB
open Backend.X64ShippedImage (Seg)
open Backend.X64ShippedAccept (Tree View)
open BootPair (token)
open BootInterrupt (regs frame)

/-! ## (1) Kernel-checked witness (data from the pilot ELF) -/

def witnessSegs : List Seg := [
  .run 0 4880,
  .lit 115 7176564634293118096192664646760011701865993066799339153460705501270312975150779432032312125161767862121217637672985679851835300596093417825829251174343884663719303780167631615964650196153828984981026345138951958045792677192447294657831760568250498089476388431932108419697291449,
  .run 0 140,
  .lit 247 6843391488482914566863365072082376594090547075832057884937258152795860862337655464080881736549880905641022579687570782508271266868129067976988199863742681800499873402146135370618556942628073137591072774220444906451072254772949127563180762006866497632156143274364870785736328671164928583643464416290780084945979897943826785198606397385772953051500929200720745661302106378488364186818313136580078408251673741795054886816998312041980353643064216578218191121889326827984279660033784775781068337465701935512950220455246902717334681708908153934542355074162352695953224712740866877793446628669349921096,
  .run 0 11002,
  .lit 40 1064967,
  .run 0 4056,
  .lit 40 1069063,
  .run 0 4056,
  .lit 40 57896044618697590646600079652705620923692373923272018193924685334464191004803,
  .run 0 4056,
  .lit 40 1067993517960580253088999714190013531209562390856171426324879120184134983491823790309829230198789,
  .run 0 12256,
  .lit 8 1060864,
  .run 0 16368,
  .lit 40 1105927,
  .run 0 4056,
  .lit 40 1110023,
  .run 0 4056,
  .lit 40 57896044618697590646600079652705620923692373923272018949503322593607425196163,
  .run 0 4056,
  .lit 40 1067993517960584995932974874661378080680246897580570817154045704846985305476373607040842962305029,
  .run 0 12256,
  .lit 8 1101824,
  .run 0 16368]

def witnessTree : Tree := .node 28712 (.node 16424 (.node 5135 (.node 4880 (.leaf (.run 0 4880)) (.node 115 (.leaf (.lit 115 7176564634293118096192664646760011701865993066799339153460705501270312975150779432032312125161767862121217637672985679851835300596093417825829251174343884663719303780167631615964650196153828984981026345138951958045792677192447294657831760568250498089476388431932108419697291449)) (.leaf (.run 0 140)))) (.node 247 (.leaf (.lit 247 6843391488482914566863365072082376594090547075832057884937258152795860862337655464080881736549880905641022579687570782508271266868129067976988199863742681800499873402146135370618556942628073137591072774220444906451072254772949127563180762006866497632156143274364870785736328671164928583643464416290780084945979897943826785198606397385772953051500929200720745661302106378488364186818313136580078408251673741795054886816998312041980353643064216578218191121889326827984279660033784775781068337465701935512950220455246902717334681708908153934542355074162352695953224712740866877793446628669349921096)) (.node 11002 (.leaf (.run 0 11002)) (.leaf (.lit 40 1064967))))) (.node 8152 (.node 4056 (.leaf (.run 0 4056)) (.node 40 (.leaf (.lit 40 1069063)) (.leaf (.run 0 4056)))) (.node 40 (.leaf (.lit 40 57896044618697590646600079652705620923692373923272018193924685334464191004803)) (.node 4056 (.leaf (.run 0 4056)) (.leaf (.lit 40 1067993517960580253088999714190013531209562390856171426324879120184134983491823790309829230198789)))))) (.node 32768 (.node 28632 (.node 12256 (.leaf (.run 0 12256)) (.node 8 (.leaf (.lit 8 1060864)) (.leaf (.run 0 16368)))) (.node 40 (.leaf (.lit 40 1105927)) (.node 4056 (.leaf (.run 0 4056)) (.leaf (.lit 40 1110023))))) (.node 8152 (.node 4056 (.leaf (.run 0 4056)) (.node 40 (.leaf (.lit 40 57896044618697590646600079652705620923692373923272018949503322593607425196163)) (.leaf (.run 0 4056)))) (.node 12296 (.node 40 (.leaf (.lit 40 1067993517960584995932974874661378080680246897580570817154045704846985305476373607040842962305029)) (.leaf (.run 0 12256))) (.node 8 (.leaf (.lit 8 1101824)) (.leaf (.run 0 16368))))))

def witness : ByteArray := ⟨((witnessSegs.map Seg.bytes).flatten).toArray⟩

set_option maxRecDepth 4096 in
theorem witnessTree_segs : witnessTree.segs = witnessSegs := by rfl

def witnessView : View witness where
  tree := witnessTree
  wf := by decide +kernel
  list := by rw [Tree.toList_segs, witnessTree_segs]; simp [witness]

theorem witness_pages : Sys.KBootPages.accept witness = true := by
  apply Backend.X64ShippedAccept.pages_of_cert witnessView <;> decide +kernel

theorem witness_check : ServicePilotOnly.check witness = true := by
  simp only [ServicePilotOnly.check, witness_pages, Bool.and_true, ServicePilotEnter.check,
    ServicePilotEnter.code, ServicePilotPublishB.check, witnessView.extract]
  decide +kernel

/-- The pilot-only premise is satisfiable. -/
theorem check_sat : ∃ b, ServicePilotOnly.check b = true := ⟨witness, witness_check⟩

/-! ## (2) Tenant B under pilot-only checks -/

/-- Loader facts for B: table cells and the B record word come from the image. -/
def LoadedB (b : ByteArray) (raw : Nat → Nat) : Prop :=
  (∀ a, ServicePilotTableRun.Cell a → raw a = byteImageMem b a) ∧
    raw (token true + 8) = byteImageMem b (token true + 8)

theorem loadedB_cold (b : ByteArray) : LoadedB b (byteImageMem b) := ⟨fun _ _ => rfl, rfl⟩

theorem record_rootB (b : ByteArray) : byteImageMem b (token true + 8) = jobCR3 b .b := rfl

theorem byteTablesB {b : ByteArray} {raw : Nat → Nat} (l : LoadedB b raw) : ByteTables b raw :=
  ServicePilotTableRun.transport (byteTables_image b) l.1

set_option maxRecDepth 8000 in
theorem path_rawB {b : ByteArray} (ok : ServicePilotOnly.check b = true) (raw : Nat → Nat)
    (k : MSt) (w : Nat → Nat)
    (record : raw (token true + 8) = jobCR3 b .b)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (frame true + 8*i) = w i)
    (cs : w 18 % 4 = 3) :
    pathB b raw k =
      some (ServicePilotReadyDerive.entered (loadedB b k) 1, ⟨w 17, w 18, w 19, w 20, w 21⟩) := by
  obtain ⟨-,-,-,-,-,st,ld,mv,-,lea,-,tss,-,sub,-⟩ := ServicePilotOnly.sites ok
  have add : byte (restoreAt b) 36 = 0x10 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,r⟩ := ServicePilotOnly.sites ok
    have := congrArg (·[26]?) r
    simpa using this
  have fr : frame true = 0x116f50 := by decide
  have tk : token true = 0x113000 := rfl
  have s17 := slot 17 (by omega) (by omega)
  have s18 := slot 18 (by omega) (by omega)
  have s19 := slot 19 (by omega) (by omega)
  have s20 := slot 20 (by omega) (by omega)
  have s21 := slot 21 (by omega) (by omega)
  rw [fr] at s17 s18 s19 s20 s21
  rw [tk] at record
  simp only [pathB, pathT, tk, st, ld, mv, lea, tss, sub, add, ServicePilotIretLink.pops, Option.bind_eq_bind,
    Option.bind, Option.pure_def, iret]
  have r1 : (if (1126400 + 8 = 1052968) then 1126400 else raw (1126400 + 8)) = jobCR3 b .b := by
    rw [ite_eq_right (by decide), record]
  have sp : 1126400 + 16384 - 176 + 8 * 15 + 16 = 1142608 + 8*17 := by decide
  simp only [upd, ite_true, r1, sp]
  simp only [Nat.reduceAdd, Nat.reduceMul] at s17 s18 s19 s20 s21 ⊢
  simp only [Nat.reduceEqDiff, ite_false, s17, s18, s19, s20, s21, cs]
  rfl

theorem path_readyB {b : ByteArray} (ok : ServicePilotOnly.check b = true) (raw : Nat → Nat)
    (k : MSt) (w : Nat → Nat)
    (record : raw (token true + 8) = jobCR3 b .b)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (frame true + 8*i) = w i)
    (cs : w 18 % 4 = 3) (tables : Tables b k.mem) (g : BootCache.NoGlobalUser k) :
    ∃ s u, pathB b raw k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ s.mem = k.mem ∧ u = ⟨w 17, w 18, w 19, w 20, w 21⟩ := by
  have pages := ServicePilotOnly.pages ok
  refine ⟨_, _, path_rawB ok raw k w record slot cs, ?_, ?_, rfl, rfl, rfl⟩
  · exact ServicePilotReadyDerive.entered_ready pages tables g (by simp [loadedB, upd])
  · show (loadedB b k).reg 1 % 2^63 = _
    simp only [loadedB, upd, ite_true]
    exact Nat.mod_eq_of_lt (jobCR3_small pages .b)

/-- `ServicePilotTenantBPublish.ready_entry` under `ServicePilotOnly.check`
and explicit loader premises (no `ServiceCapstone`, no run). -/
theorem ready_entry {b : ByteArray} (ok : ServicePilotOnly.check b = true) {raw : Nat → Nat}
    (l : LoadedB b raw) {rax : Nat} (sel : rax = token true)
    (f17 : raw (frame true + 8*17) = 0x200002) (f18 : raw (frame true + 8*18) % 4 = 3) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    ∃ s u, pathT b rax raw k = some (s, u) ∧ pathB b raw k = some (s, u) ∧
      restorePathB b raw k = some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) ∧
      restoreXB b raw k = restorePathB b raw k ∧ restoreLB b raw r k = restorePathB b raw k ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro k w
  have pages := ServicePilotOnly.pages ok
  have bytes := byteTablesB l
  obtain ⟨s, u, h, rd, c, lv, m, hu⟩ := path_readyB ok raw k w (l.2.trans (record_rootB b))
    (fun _ _ _ => rfl) f18
    (ServicePilotReadyClose.supervisor_tables bytes .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  refine ⟨s, u, (ServicePilotTenantBPublish.pathT_token sel raw k).trans h, h,
    by simp only [restorePathB, h, Option.map_some],
    restoreXB_eq pages raw k, restoreLB_eq pages bytes r k, rd, c, lv, m, hu, ?_, ?_⟩
  · rw [hu]; exact f17
  · rw [hu]; exact f18

/-- `ServicePilotPublishB.ready_published` under `ServicePilotOnly.check`:
RAX is read by the pilot call site from `z`, given the publish premises. -/
theorem ready_published {b : ByteArray} (ok : ServicePilotOnly.check b = true) {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*BootPair.result) false)
    (held : z.m.mem (8*BootPair.result) = token true)
    {raw : Nat → Nat} (l : LoadedB b raw)
    (f17 : raw (frame true + 8*17) = 0x200002) (f18 : raw (frame true + 8*18) % 4 = 3) :
    let k := ServicePilotReadyDerive.supervisor b raw .b
    let w := fun i => raw (frame true + 8*i)
    BootCallSite.nextPC ServicePilotPublishB.pilotSite z = ServicePilotPublishB.pilotSite.resumePC ∧
    ∃ s u, pathT b ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k = some (s, u) ∧
      Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧
      u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3 := by
  intro k w
  obtain ⟨-, rax, n, -⟩ :=
    ServicePilotPublishB.publish_path (ServicePilotOnly.publishB ok) hit held raw k
  obtain ⟨s, u, h, -, -, -, -, rd, c, lv, -, hu, a, d⟩ := ready_entry ok l rax f17 f18 0
  exact ⟨n, s, u, h, rd, c, lv, hu, a, d⟩

end FormLang.Architecture.ServicePilotOnlyB
