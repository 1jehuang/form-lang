import FormLang.Architecture.ServiceResidentRelayLimit
import FormLang.Architecture.ServiceResidentRelayReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
/-- An endpoint records the actual reason control stopped. Before the probe
there is no authorization claim: only the masks and packet syntax were read. -/
inductive End (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) : Nat → State → Prop where
  | prior {n t ok} : Done.Finished x ie st d f n t → Done.Bus.output x t = some (0xf4,Scrub.codeFor ok) →
      End ram x ie st d f n t
  | probe {n h s b j y v} : Submit.Dispatch ram x ie st d f (List.replicate n .cpu) s h →
      Submit.Opening ram x h b st d s j → Submit.Loaded ram x h b st d s j y v →
      End ram x ie st d f (n + Submit.price b s.reads j) (.active v)
  | reject {n h s k u v} : Submit.Dispatch ram x ie st d f (List.replicate n .cpu) s h →
      Submit.Rejected ram x h st d s k u v →
      End ram x ie st d f (n + k + 20532) (.scrub v (Done.last v false))

variable {ram c plan x ie st d f n s h b j k u y v}

theorem follow (boot : Startup.Run ram c plan x) (a : Submit.Dispatch ram x ie st d f
    (List.replicate n .cpu) s h) (path : Submit.Trail st d k s u) :
    launch x ie st d f (n+k) = some (.active u) := by
  have start := initial boot a.launch.trace.actual
  rw [count] at start
  unfold launch at start ⊢
  rw [cpu_add,start]
  exact intake path x ie f

private theorem tail_run {t z} (p : launch x ie st d f n = some t)
    (eq : Done.hand ie u = t) (ret : Mask.Trail st d j u v) (pc : v.pc = 0x1003da)
    (r : Done.runAt x ie st d f k (Done.hand ie u) = some z) :
    launch x ie st d f (n+k) = some z := by
  unfold launch at p ⊢
  rw [cpu_add,p,Option.bind_some,← eq,post_eq ret pc]
  exact r

theorem completed {t} (boot : Startup.Run ram c plan x) (a : End ram x ie st d f n t) :
    Limit x ie st d f n t := by
  cases a with
  | @prior _ t _ path out =>
    apply limit boot (initial boot path.actual)
    have e := path.done
    cases t with
    | active => contradiction
    | _ => exact e
  | probe start _ load => exact limit boot (follow boot start load.path.path) load.entry.2.1
  | @reject n _ s k u v start bad =>
    have front := follow boot start bad.path.path
    obtain ⟨run,out⟩ := Submit.cleanup (bad.endAt f) ie
    have hand : Done.hand ie u = .active u := ite_eq_right (by rw [bad.pc]; decide)
    refine limit boot ?_ out
    exact tail_run front hand bad.ret bad.back.pc run

#print axioms End
#print axioms follow
#print axioms completed

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
