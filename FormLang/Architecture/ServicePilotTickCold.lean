import FormLang.Architecture.ServicePilotTickReturn
import FormLang.Architecture.ServicePilotTickContext
import FormLang.Architecture.ServicePilotTickFlush
import FormLang.Architecture.ServicePilotTickAccess

/-! Re-entry after a continuing timer. Combine the linked CR3 and memory path
with the register restore, then recheck the pending instruction on that same
user state. Translation queries are separate observations of this state,
not a claim that the old warm trace can simply be replayed. -/
namespace FormLang.Architecture.ServicePilotTickCold
open Backend.X64 Sys.KBootPages
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLoadedText (decodeAt)
open ServicePilotLiveDecode (bytes Text)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickReturn (Returned)
open ServicePilotTickReturn renaming post → reloadState
open ServicePilotPrefixTimer (supervisor view)
open ServicePilotTickUser (user)
open ServicePilotDenied (TableByte frame_val)

variable {y h d : XSt} {pc left : Nat} {v : St} {gf : Nat → Nat} {irr : Nat → Bool}

/-- The first range includes A's tables and private pages. Two more cells hold the job root and peer. The last range starts
at B's tables, past A's job slot, hardware frame and dispatcher stack. -/
private def Protected (a : Nat) : Prop :=
  (0x103000 ≤ a ∧ a < 0x109000) ∨ a = 0x109008 ∨ a = 0x109010 ∨ 0x10d000 ≤ a

private theorem footprint (r : Returned y pc v gf irr h d left) (a : Nat) (p : Protected a) :
    (reloadState d).m.mem a = (supervisor y).m.mem a := by
  unfold Protected at p
  have outside : ServicePilotTickDispatch.Outside a := by
    rw [ServicePilotTickDispatch.Outside,
      show BootWrapped.stack false = 0x10cf48 by decide,
      show 8*BootPair.result = 0x101130 by decide,
      show 8*BootPair.slot false = 0x109000 by decide]
    omega
  rw [reloadState, r.dispatch.outside a outside,
    r.charged.outside a (by rw [frame_val]; omega)
      (by rw [show BootPair.token false = 0x109000 by decide]; omega)]
  exact ServicePilotDenied.install_mem (supervisor y) (BootGate.trap .timer v gf) a
    (by unfold BootInterrupt.current; omega) (by rw [frame_val]; omega)

private theorem tables (r : Returned y pc v gf irr h d left) (ready : BootCacheWalk.Ready pilot .a y.m) :
    BootCacheLive.Tables pilot (reloadState d).m.mem := by
  apply ServicePilotFetchResidue.tables_agree (ServicePilotExitBridge.primed_warm ready).1.live.tables
  intro t a table
  apply footprint r
  unfold Protected
  cases t <;> simp only [TableByte, root] at table <;> omega

private theorem unchanged (r : Returned y pc v gf irr h d left)
    (ready : BootCacheWalk.Ready pilot .a y.m) (a : Nat)
    (loc : privateByte .a a ∨ privateByte .b a ∨ 0x117000 ≤ a ∨
      a = BootPair.token false + 8 ∨ a = BootPair.token false + 16) :
    (reloadState d).m.mem a = y.m.mem a := by
  simp only [privateByte, root, show BootPair.token false = 0x109000 by decide] at loc
  rw [footprint r a (by unfold Protected; omega)]
  exact ServicePilotDeliveredAD.primeAD_off ready false (by
    intro t; cases t <;> simp only [TableByte, root] <;> omega)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {prev next z out : XSt}
    {q : Request} {b m k : Nat} {u : St}

/-- The dispatcher invalidates translations but keeps the bytes and registers
needed by the interrupted job. The remaining credit is not reset. -/
structure Fresh (left : Nat) (y x : XSt) : Prop where
  agrees : ServicePilotTickUser.Agrees y x
  ready : BootCacheWalk.Ready pilot .a x.m
  empty : x.m.tlb = fun _ _ => none
  key : x.m.pkru = 0
  job : x.m.cr3 = jobCR3 pilot .a
  record : x.m.mem (BootPair.token false + 8) = y.m.mem (BootPair.token false + 8)
  peer : x.m.mem (BootPair.token false + 16) = y.m.mem (BootPair.token false + 16)
  controller : ∀ a, 0x117000 ≤ a → x.m.mem a = y.m.mem a
  budget : x.m.mem (BootPair.token false + 40) = left
  idle : x.m.mem 0x113000 = 0
  privateEq : ∀ t a, privateByte t a → x.m.mem a = y.m.mem a

theorem fresh (r : Returned y pc v gf irr h d left)
    (ready : BootCacheWalk.Ready pilot .a y.m) (key : y.m.pkru = 0)
    (inactive : ∀ tag : Nat, tag ≠ 0 → (supervisor y).m.tlb tag = fun _ => none)
    (scratch : St) :
    ∃ t u, ServicePilotTickPath.Loaded y pc (reloadState d) t ∧
      ServicePilotTickRestore.Restored y pc (reloadState d) scratch u ∧
      ServicePilotTickIret.Allowed u ∧ Fresh left y (user t u) := by
  obtain ⟨t, ld⟩ := r.loaded
  obtain ⟨u, rr, allowed⟩ := r.restored scratch
  have inactive' : ∀ tag : Nat, tag ≠ 0 → (reloadState d).m.tlb tag = fun _ => none := by
    rw [reloadState, r.dispatch.stable.tlb, r.charged.tlb]
    exact inactive
  have key' : (reloadState d).m.pkru = 0 := by
    rw [reloadState, r.dispatch.stable.pkru, r.charged.pkru]
    exact key
  obtain ⟨ctx, empty, clean⟩ := ServicePilotTickFlush.flush ld ready.live.certified
    (tables r ready) inactive' key'
  have keep := unchanged r ready
  have same : (user t u).m.mem = (reloadState d).m.mem := ld.memory
  refine ⟨t, u, ld, rr, allowed, ServicePilotTickUser.restored t rr,
    ServicePilotTickUser.ready ctx u, empty, clean, ld.cr3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact keep _ (.inr (.inr (.inr (.inl rfl))))
  · rw [same]; exact keep _ (.inr (.inr (.inr (.inr rfl))))
  · intro a lo; rw [same]; exact keep _ (.inr (.inr (.inl lo)))
  · rw [same]; exact r.budget
  · rw [same]; exact r.idle
  · intro tenant a loc
    rw [same]
    cases tenant
    · exact keep a (.inl loc)
    · exact keep a (.inr (.inl loc))

/-- The rebuilt user state is cold, not identical to the interrupted one.
In particular the live charged budget is two, and the TLB is empty. -/
structure Cold (ram : Bytes) (y : XSt) (pc : Nat) (x : XSt) : Prop extends Fresh 2 y x where
  text : Text (load pilot ram) x
  fetch : ServicePilotOneLoad.Fetch (load pilot ram) x
  decode : decodeAt (bytes x) pc = decodeAt (bytes y) pc
  pending : ∃ i len, decodeAt (bytes x) pc = some (i,len) ∧
    0 < len ∧ pc + len ≤ 0x2001a2 ∧ attempt x i = attempt y i ∧
    ∀ {wr a width}, attempt x i = some (wr,a,width) → Private x wr a width

/-- Choose the same linked path, return frame and incoming state as
the first-tick proof. There is no premise about a successful next fetch,
data translation, or which instruction was interrupted. -/
theorem after_tick (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030
      (ServicePilotCallWarm.post (entryState s prev q u)) pc y k)
    (r : Returned y pc (view (load pilot ram) u y pc) s.gf irr h d) (scratch : St) :
    ∃ t v, ServicePilotTickPath.Loaded y pc (reloadState d) t ∧
      ServicePilotTickRestore.Restored y pc (reloadState d) scratch v ∧
      ServicePilotTickIret.Allowed v ∧ Cold ram y pc (user t v) := by
  have atPC := call.decoded.run.every_prefix seg
  have bound := call.every seg
  obtain ⟨-, key, inactive⟩ := ServicePilotTickContext.context call seg
  obtain ⟨t, v, ld, rr, allowed, f⟩ := fresh r bound.timer.ready key inactive scratch
  have text : Text (load pilot ram) (user t v) := by
    intro a lo hi
    rw [f.controller a (by omega)]
    exact atPC.text a lo hi
  have eq := (text.decode_eq bound.timer.code.1).trans atPC.agree.symm
  obtain ⟨i, len, dec, -, pos, last, -⟩ := atPC.next
  exact ⟨t, v, ld, rr, allowed, f, text,
    ServicePilotOneLoad.fetch text (ServicePilotTextFetch.of_empty f.ready f.empty), eq,
    i, len, eq.trans dec, pos, last,
    ServicePilotTickAccess.transfer (bound.operand dec) f.agrees f.ready f.empty f.key⟩

#print axioms fresh
#print axioms after_tick

end FormLang.Architecture.ServicePilotTickCold
