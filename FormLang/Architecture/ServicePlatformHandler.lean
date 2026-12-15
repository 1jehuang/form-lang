import FormLang.Architecture.ServicePlatformHandlerPart
import FormLang.Architecture.ServicePlatformHandlerReset
import FormLang.Architecture.ServicePlatformHandlerSerial
import FormLang.Architecture.ServicePlatformHandlerReads
import FormLang.Architecture.ServicePlatformRoute

/-! One PC trace per normalized software exit. The row's local cursor and log
survive both nested calls. Nothing here turns the code snapshot or the warm
supervisor projection into a physical cache or interrupt-delivery theorem. -/
namespace FormLang.Architecture.ServicePlatformHandler
open Backend.X64
open BootSerialReturn (S)
open ServicePlatformHandlerStep (run)
open ServicePlatformFrontStep (start)
open ServicePlatformExitReport (entry)
open ServicePlatformRoute (Routed)
open ServicePlatformExitCuts (Input)

variable {lsr : Nat → Nat} {m : BootByteWalk.Bytes} {x y : XSt} {t : S} {n : Nat} {i : Bool}

theorem trans {a b c : S} {j k : Nat}
    (p : run lsr m j a = some b) (q : run lsr m k b = some c) :
    run lsr m (j+k) a = some c := ServicePlatformHandlerRun.trans p q

def returned (t : S) (y : XSt) : S :=
  {t with x := ServicePlatformInitABI.back y, pc := 0x100521}

theorem row (r : Routed lsr m x t n i) :
    run lsr m (39+n) (start x) = some t :=
  by
    have first := trans (ServicePlatformHandlerPart.front lsr r.front)
      (ServicePlatformHandlerPart.guardPC lsr r.path)
    have result := trans first (ServicePlatformHandlerSerial.serial r.run)
    exact result

theorem enter (r : Routed lsr m x t n i) :
    run lsr m (39+n+15) (start x) = some (ServicePlatformReset.target t) :=
  by
    have result := trans (row r) (ServicePlatformHandlerPart.setup lsr r.reset)
    exact result

def count (n : Nat) := 39 + n + 15 + 11284

theorem execute (r : Routed lsr m x t n i) (h : Input i m x (entry t) y) :
    run lsr m (count n) (start x) = some (returned t y) :=
  by
    have result := trans (enter r) (ServicePlatformHandlerReset.reset h lsr t)
    exact result

/-- Any actual prefix on another oracle is the same cut when the consumed
    samples agree. Its suffix still lands on the original RET state. -/
theorem cut (r : Routed lsr m x t n i) (h : Input i m x (entry t) y)
    (j : Nat) (le : j ≤ count n) :
    ∃ v, run lsr m j (start x) = some v ∧ v.reads ≤ t.reads ∧
      run lsr m (count n-j) v = some (returned t y) ∧
      ∀ other : Nat → Nat, (∀ a, a < v.reads → other a = lsr a) →
        run other m j (start x) = some v := by
  obtain ⟨v,pre,suf⟩ := ServicePlatformHandlerRun.split (execute r h) j le
  exact ⟨v,pre,(ServicePlatformHandlerReads.bounds suf).1,suf,
    fun _ agree => ServicePlatformHandlerReads.transfer pre (fun a _ lt => agree a lt)⟩

#print axioms trans
#print axioms row
#print axioms enter
#print axioms execute
#print axioms cut
end FormLang.Architecture.ServicePlatformHandler
