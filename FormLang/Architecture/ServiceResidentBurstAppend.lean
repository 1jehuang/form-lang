import FormLang.Architecture.ServiceResidentBurstRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

theorem join (ps qs : List Action) (pc : Nat) (x : XSt) :
    run (ps ++ qs) pc x = (do
      let (p,y,rs) ← run ps pc x
      let (e,z,ss) ← run qs p y
      pure (e,z,rs ++ ss)) := by
  induction ps generalizing pc x with
  | nil =>
    simp only [List.nil_append, run, Option.bind_eq_bind, Option.bind]
    cases run qs pc x <;> rfl
  | cons a ps ih =>
    cases a <;> simp only [List.cons_append, run, ih, bind_assoc, pure_bind]

theorem compose {ps qs : List Action} {pc p e x y z rs ss}
    (h : run ps pc x = some (p,y,rs)) (j : run qs p y = some (e,z,ss)) :
    run (ps ++ qs) pc x = some (e,z,rs ++ ss) := by
  simp [join, h, j]

#print axioms join
#print axioms compose

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
