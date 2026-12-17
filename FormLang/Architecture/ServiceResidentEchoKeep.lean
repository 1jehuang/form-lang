import FormLang.Architecture.ServiceResidentEchoText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Text.keep {m m' : Prime.Mem} (t : Text m)
    (h : ∀ a, 0x11e000 ≤ a → a < 0x11ecef → m' a = m a) : Text m' := by
  have blocks (a n : Nat) (lo : 0x11e000 ≤ a) (hi : a + n ≤ 0x11ecef) :
      ServiceLoader.block (Prime.image m') a n = ServiceLoader.block (Prime.image m) a n := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [h _ (by omega) (by omega)]
  constructor <;> rw [blocks _ _ (by decide) (by decide)]
  · exact t.reader
  · exact t.body
  · exact t.inline
  · exact t.check

theorem Text.put {x : XSt} (t : Text x.m.mem) {p : Nat} (lt : p < 0x11e000)
    (v : UInt8) : Text (Echo.put x p v).m.mem := by
  apply t.keep
  intro a lo _
  exact ServiceResidentPacked.store_frame (touch x p) p v a (by unfold cell; omega)

theorem Text.word {x : XSt} (t : Text x.m.mem) {p : Nat} (lt : p < 0x11e000)
    (v : Nat) : Text (Issue.put x p v).m.mem := by
  apply t.keep
  intro a lo _
  have ne : a ≠ p := by omega
  simp [Issue.put, X86.upd, ne, touch]

#print axioms Text.keep
#print axioms Text.put
#print axioms Text.word
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
