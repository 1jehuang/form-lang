import FormLang.Architecture.ServicePilotNormal

/-! Trusted zero-argument probe calls through the supervisor restore projection.
Execution of the selected guest is separate. -/
namespace FormLang.Architecture.ServicePilotProbeStart
open Backend.X64
open BootPair (token)
open Sys.X86Trap (St)
open ServicePilotFrame (build Initial)
open ServicePilotEnter (request code guardPC)
open ServicePilotCallerFrame (Stack Saved before prologue publish)
open ServicePilotFrameMachine (Prepared Source)
open ServicePilotNormal (guest)
open ServicePilotWitnessElf (pilot)

structure Input (x : XSt) (vec : Nat) : Prop where
  loaded : Source pilot x
  peer : x.m.mem (token false + 16) = token true
  vector : x.m.mem 0x117000 = vec
  stack : Stack x
  tag : x.r 7 = 0
  base : x.r 6 = 0
  len : x.r 2 = 0
  gas : x.r 1 = 0

structure Started (x : XSt) (vec : Nat) (scratch u : St) : Prop where
  guard : guardPC (code pilot) (x.r 7) (x.r 2) (x.r 1) = 0x100432
  saved : Saved x
  frame : build (before x) (request x) =
    publish (code pilot) (build (prologue (code pilot) x) (request x))
  selected : BootTSS.resumeAt pilot (token false) = some (BootTSS.planned pilot false)
  restore : BootRestore.execute pilot
    (BootRestore.view (build (before x) (request x)) false scratch) = some u
  initial : Initial (request x) u
  ip : u.rip = if vec = 6 then 0x200009 else 0x200019
  job : (guest pilot x u).m.cr3 = Sys.KBootPages.jobCR3 pilot .a
  prepared : Prepared pilot (before x) (request x) u
  vector : (guest pilot x u).m.mem 0x117000 = vec
  budget : (guest pilot x u).m.mem (token false + 40) = 3
  peer : (guest pilot x u).m.mem (token false + 16) = token true

private theorem Input.saved_source {x vec} (h : Input x vec) (s : Saved x) : Source pilot (before x) := by
  refine h.loaded.transport ?_ (s.below _ (by decide) (by decide) (by decide))
  intro a cell
  have := ServicePilotTableRun.cell_range cell
  exact s.below a (by omega) (by omega) (by omega)

private theorem user_off (b : ByteArray) (x : XSt) (q : ServicePilotFrame.Request) (u : St)
    (a : Nat) (n : ¬ ServicePilotKeptMasked.Masked a) :
    (ServicePilotFrameMachine.user b x q u).m.mem a =
      (build x q).m.mem a :=
  ServicePilotIretReady.view_off n

theorem start {x vec} (h : Input x vec) (kind : vec = 6 ∨ vec = 32) (scratch : St) :
    ∃ u, Started x vec scratch u := by
  have ok := ServicePilotRetirement.pilot_checks
  have en := ServicePilotOnly.enter ok.image
  have pass : guardPC (code pilot) (x.r 7) (x.r 2) (x.r 1) = 0x100432 := by
    rw [ServicePilotEnter.guards en,h.tag,h.len,h.gas]
    exact ite_eq_left ⟨by decide,by decide,rfl⟩
  have small : (request x).count ≤ 256 := by simp [request,h.len]
  have tag : (request x).tag ≤ 255 := by simp [request,h.tag]
  have s := ServicePilotCallerFrame.saves en h.stack
  have site : ServicePilotRestore.check pilot := Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (ServicePilotOnly.resume ok.image), beq_iff_eq.mpr (ServicePilotOnly.restore ok.image)⟩
  obtain ⟨u,restore,initial⟩ := ServicePilotRestore.returns site (before x) (request x) scratch
    (ServicePilotEnter.selected en x).2
  have p := ServicePilotFrameMachine.prepare_live ok.image (h.saved_source s) small tag initial
  obtain ⟨v,_,_,root,same⟩ := ServicePilotFrameMachine.path_live ok.image (h.saved_source s) small initial
  have job : (guest pilot x u).m.cr3 = Sys.KBootPages.jobCR3 pilot .a := (congrArg X86.MSt.cr3 same).trans root
  refine ⟨u,pass,s,ServicePilotCallerFrame.commute en x _ small (.inl h.len),ok.resume,
    restore,initial,initial.ip.trans ?_,job,p,
    (p.controller _ (by decide)).trans (s.vector.trans h.vector),?_,
    p.peer.trans (s.peer.trans h.peer)⟩
  · rcases kind with rfl | rfl <;> simp [ServicePilotFrame.entry,request,h.vector]
  · exact (user_off pilot (before x) (request x) u (token false + 40) (by decide)).trans
      ((ServicePilotRecordLink.build_frame (before x) _ small (token false + 40) (by decide)).trans s.budget)

#print axioms start
end FormLang.Architecture.ServicePilotProbeStart
