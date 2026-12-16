import FormLang.Architecture.ServiceResidentPrimeStep
import FormLang.Architecture.ServiceResidentPrimePreserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

def linkIter (s : S) : S :=
  act .back 2 (act .cmpCount 3 (act .store 4 (act .lea 8 (act .mask 3
    (act .copy 2 (act .stride 4 (act .inc 3 s)))))))

private theorem link_addr (i : Nat) (lt : i < 16) :
    sub (add (0x600218 + 32*i) 32 64) 32 = 0x600218 + 32*i := by
  unfold sub add
  omega

theorem link_store (s : S) (i : Nat) (lt : i < 16) :
    Allowed (sub (add (linking s i).dx 32 64) 32) := by
  simp only [linking, link_addr i lt]
  right
  unfold Scheduler.GP
  omega

theorem link_iter (s : S) (i : Nat) (lt : i < 16) :
    linkIter (linking s i) = linking s (i+1) := by
  have inc : add i 1 32 = i+1 := by unfold add; omega
  have copy : (i+1) % 2^32 = i+1 := by omega
  have stride : add (0x600218 + 32*i) 32 64 = 0x600218 + 32*(i+1) := by
    unfold add; omega
  have lea : add (4*((i+1)%16)) 64 64 = 64 + 4*((i+1)%16) := by
    unfold add; omega
  simp only [linkIter, act, linking, linked, Nat.ne_of_lt lt, inc, copy,
    lea, link_addr i lt, Nat.succ_ne_zero, ↓reduceIte]
  rw [stride]
  simp [beq_iff_eq]

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
