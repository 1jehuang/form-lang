import FormLang.Architecture.ServiceResidentNonceRun
import FormLang.Architecture.ServiceResidentNonceFrame
import FormLang.Architecture.ServiceResidentNonceText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked
open ServicePilotWirePoll (Status)

/-- IN advances RX alone. MOV writes its low byte, leaving both following
instruction fetches in the live packed memory intact. -/
theorem store_byte {x : XSt} (t : Text x.m.mem) (st d : Status) (r i k ax : Nat)
    (lt : r < 8) : run st d 6 (readable x r i k ax) = some (stored x r i k ax (d r)) := by
  have live : Text (store x (0x11b408+r) (d r)).m.mem := by
    apply t.move
    intro a ne
    apply store_frame
    unfold cell
    omega
  refine fire (at_11e245 t) rfl (by decide) rfl ?_
  refine fire (at_11e249 t) rfl (by decide) rfl ?_
  refine fire (at_11e24e t) rfl (by decide) rfl ?_
  refine fire (at_11e24f t) rfl (by decide) rfl ?_
  let p := (0x11b408+r+1)%2^64
  change run st d 2 ⟨⟨0x11e252,0x11b018,Hello.sampled ax (d r),k,0x3f8,p,p == 0,i,Hello.bytes⟩,
    store x ((p+2^64-1)%2^64) (Hello.sampled ax (d r)).toUInt8,r+1⟩ = _
  rw [Hello.low, show (p+2^64-1)%2^64 = 0x11b408+r by unfold p; omega]
  refine fire (at_11e252 live) rfl (by decide) rfl ?_
  refine fire (at_11e259 live) rfl (by decide) rfl ?_
  change some ({beginAt (store x (0x11b408+r) (d r)) (r+1) i (Hello.sampled ax (d r)) k
    0x3f8 (p == 0x11b410) with di := p, pc := if p == 0x11b410 then 0x11e25b else 0x11e222}) = _
  have cmp : (p == 0x11b410) = (r+1 == 8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    unfold p
    omega
  rw [cmp, show p = 0x11b408+(r+1) by unfold p; omega]
  simp only [beq_iff_eq]
  rfl

#print axioms store_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
