import FormLang.Architecture.ServiceResidentRefusalView
import FormLang.Architecture.ServiceResidentRefusalEpilogue
import FormLang.Architecture.ServiceResidentRefusalWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- At a given elapsed time and remaining budget there is an observable
state with the replay, wire and frame guarantees in Cut. -/
def Reached (origin v : XSt) (ie : Bool) (st d : Status) (i r : Nat) (out : List UInt8)
    (k left : Nat) : Prop := ∃ z y, Cut origin v ie st d i r out k left z y

variable {origin v ie st d i r out n left x j l sent b}

/-- The return and wipe have no UART, wake or scheduling decisions. -/
theorem Cut.extend (p : Cut origin v ie st d i r out n left (.fault j l sent ⟨0x11e77c,x⟩)
    ⟨j,l,sent,x⟩) {k : Nat} {z : State} {y : XSt}
    (see : view z = some ⟨j,l,sent,y⟩) (mem : y.m.mem = x.m.mem)
    (wipe : Wiping (20534-k) z)
    (path : ∀ (u w : Status) (g : Mask.Supply),
      run origin ie u w g k (.fault j l sent ⟨0x11e77c,x⟩) = some z) :
    Reached origin v ie st d i r out (n+k) (20534-k) := by
  refine ⟨z,⟨j,l,sent,y⟩,see,p.status,p.data,p.output,?_,wipe,?_⟩
  · exact fun a h => (congrFun mem a).trans (p.memory a h)
  · exact fun u w g h f => link (p.replay u w g h f) (path u w g)

private theorem scrub_only {origin ie st d g u w f v k t} :
    run origin ie st d g k (.post (.scrub v t)) = run origin ie u w f k (.post (.scrub v t)) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [run,run,step,step,Done.stepAt,Done.stepAt]
    let m := bytes (Enroll.machine v)
    cases Scrub.step (Scrub.ram m) (Scrub.live m) t with
    | none => rfl
    | some a => exact ih (t := a)

private theorem replay {ie : Bool} {t : Scrub.S} {k : Nat} {f : Mask.Supply}
    (a : Recovery origin x st d j l sent b)
    (path : run origin ie st d f (11+k) (.fault j l sent ⟨0x11e77c,x⟩) = some (.post (.scrub b t)))
    (u w : Status) (g : Mask.Supply) :
    run origin ie u w g (11+k) (.fault j l sent ⟨0x11e77c,x⟩) = some (.post (.scrub b t)) := by
  obtain ⟨q,_,tail,_,_,_,go⟩ := a.return_at ie 9 (by decide)
  have eq : q = b := tail
  subst q
  rw [run_add,go st d f] at path
  rw [run_add,go u w g]
  simp only [Done.hand,a.saved.pc,ite_true,Option.bind_some] at path ⊢
  exact scrub_only.trans path

theorem Recovery.scrub_cut (a : Recovery origin x st d j l sent b)
    (p : Cut origin v ie st d i r out n left (.fault j l sent ⟨0x11e77c,x⟩) ⟨j,l,sent,x⟩)
    (k : Nat) (le : k ≤ 20523) :
    Reached origin v ie st d i r out (n+(11+k)) (20534-(11+k)) := by
  obtain ⟨t,h,q⟩ := a.wipe_at ie (fun _ => none) k le
  refine p.extend (z := .post (.scrub b t)) (y := Enroll.machine b) ?_ a.mem ?_ (replay a h)
  · simp only [view,a.reads,a.rx,a.sent]
  · exact ⟨k,by omega,q⟩

#print axioms Cut.extend
#print axioms Recovery.scrub_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
