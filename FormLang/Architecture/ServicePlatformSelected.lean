import FormLang.Architecture.ServicePlatformExitFrame

/-! The interface to B after A's dispatch. Unchanged bytes exclude A's scrub,
    handler stack, current/result slots and the precise quota write ranges.
    B's private pages and all 22 words of its frame have stronger contracts. -/
namespace FormLang.Architecture.ServicePlatformSelected
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)

structure Selected (v : XSt) (a : Event) (z : XSt) : Prop where
  root : (output z).m.cr3 = 0x103000
  selected : (output z).r 0 = 0x113000
  dead : (output z).m.mem 0x109000 = 0
  clean : ∀ j, Sys.KBootPages.privateByte .a j → byte (output z) j = 0
  peer : ∀ j, Sys.KBootPages.privateByte .b j → byte (output z) j = ServicePlatformShim.memory v j
  saved : ∀ j, j < 22 → (output z).m.mem (BootInterrupt.frame true + 8*j) =
    word (byte v) (BootInterrupt.frame true + 8*j)
  off : ∀ j, (j < 0x107000 ∨ 0x109008 ≤ j) → (j < 0x10cf08 ∨ 0x10d000 ≤ j) →
    (j < 0x101130 ∨ 0x101138 ≤ j) → (j < 0x4001e0 ∨ 0x4001e8 ≤ j) →
    (j < 0x600208 ∨ 0x600220 ≤ j) → byte (output z) j = a.ram j

theorem project {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformExitGate.Delivered ram x v u s m gf a)
    (o : ServicePlatformExitTail.Done p x v s a t n y z) : Selected v a z :=
  ⟨ServicePlatformExitFrame.root d o,o.retired.selected,o.retired.dead,o.retired.clean,
    o.retired.peer,o.retired.saved,fun j body stack result _ _ =>
      ServicePlatformExitFrame.off d o j body stack result⟩

theorem tables {ram x v u s m gf a z}
    (d : ServicePlatformExitGate.Delivered ram x v u s m gf a) (o : Selected v a z) :
    ServicePlatformUserTables.Tables (byte (output z)) := by
  intro tenant l hl i hi
  have same : word (byte (output z)) ((Sys.KBootPages.root tenant + l)*4096 + 8*i) =
      word m ((Sys.KBootPages.root tenant + l)*4096 + 8*i) := by
    apply ServicePlatformYieldState.agree
    intro j lo high
    have range : Sys.KBootPages.root tenant = 259 ∨ Sys.KBootPages.root tenant = 269 := by
      cases tenant <;> decide
    exact (o.off j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (ServicePlatformExitSample.off d.live d.normal j (by omega))
  rw [same]
  exact d.live.tables tenant l hl i hi

#print axioms project
#print axioms tables
end FormLang.Architecture.ServicePlatformSelected
