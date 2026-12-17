import FormLang.Architecture.ServiceResidentTransmitDecode
import FormLang.Architecture.ServiceResidentTransmitText
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
private theorem live {m pc a n xs op k} (block : ServiceLoader.block (Prime.image m) a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "linked_tx " b:term : tactic =>
  `(tactic| exact live $b (by decide) (by decide) (by decide) (fun _ => rfl))

theorem at_11e848 {m} (t : Text m) : fetch m 0x11e848 = some (.nonce, 5) := by
  linked_tx t.receipt

theorem at_11e84d {m} (t : Text m) : fetch m 0x11e84d = some (.limit, 5) := by
  linked_tx t.receipt

theorem at_11e852 {m} (t : Text m) : fetch m 0x11e852 = some (.jmp false 17, 2) := by
  linked_tx t.receipt

theorem at_11e854 {m} (t : Text m) : fetch m 0x11e854 = some (.nop, 4) := by
  linked_tx t.receipt

theorem at_11e858 {m} (t : Text m) : fetch m 0x11e858 = some (.testTx, 2) := by
  linked_tx t.receipt

theorem at_11e85a {m} (t : Text m) : fetch m 0x11e85a = some (.jne false 21, 2) := by
  linked_tx t.receipt

theorem at_11e85c {m} (t : Text m) : fetch m 0x11e85c = some (.dec, 3) := by
  linked_tx t.receipt

theorem at_11e85f {m} (t : Text m) : fetch m 0x11e85f = some (.je true 233, 6) := by
  linked_tx t.receipt

theorem at_11e865 {m} (t : Text m) : fetch m 0x11e865 = some (.status, 2) := by
  linked_tx t.receipt

theorem at_11e867 {m} (t : Text m) : fetch m 0x11e867 = some (.input, 1) := by
  linked_tx t.receipt

theorem at_11e868 {m} (t : Text m) : fetch m 0x11e868 = some (.testError, 2) := by
  linked_tx t.receipt

theorem at_11e86a {m} (t : Text m) : fetch m 0x11e86a = some (.je true 20, 2) := by
  linked_tx t.receipt

theorem at_11e86c {m} (t : Text m) : fetch m 0x11e86c = some (.jmp true 245, 5) := by
  linked_tx t.receipt

theorem at_11e871 {m} (t : Text m) : fetch m 0x11e871 = some (.bumpDI, 4) := by
  linked_tx t.receipt

theorem at_11e875 {m} (t : Text m) : fetch m 0x11e875 = some (.data, 3) := by
  linked_tx t.receipt

theorem at_11e878 {m} (t : Text m) : fetch m 0x11e878 = some (.loadDI, 4) := by
  linked_tx t.receipt

theorem at_11e87c {m} (t : Text m) : fetch m 0x11e87c = some (.output, 1) := by
  linked_tx t.receipt

theorem at_11e87d {m} (t : Text m) : fetch m 0x11e87d = some (.endNonce, 7) := by
  linked_tx t.receipt

theorem at_11e884 {m} (t : Text m) : fetch m 0x11e884 = some (.jne true 57, 2) := by
  linked_tx t.receipt

theorem at_11e886 {m} (t : Text m) : fetch m 0x11e886 = some (.number, 5) := by
  linked_tx t.receipt

theorem at_11e88b {m} (t : Text m) : fetch m 0x11e88b = some (.limit, 5) := by
  linked_tx t.receipt

theorem at_11e890 {m} (t : Text m) : fetch m 0x11e890 = some (.jmp false 19, 2) := by
  linked_tx t.receipt

theorem at_11e892 {m} (t : Text m) : fetch m 0x11e892 = some (.nop, 6) := by
  linked_tx t.receipt

theorem at_11e898 {m} (t : Text m) : fetch m 0x11e898 = some (.testTx, 2) := by
  linked_tx t.receipt

theorem at_11e89a {m} (t : Text m) : fetch m 0x11e89a = some (.jne false 21, 2) := by
  linked_tx t.receipt

theorem at_11e89c {m} (t : Text m) : fetch m 0x11e89c = some (.dec, 3) := by
  linked_tx t.receipt

theorem at_11e89f {m} (t : Text m) : fetch m 0x11e89f = some (.je true 297, 6) := by
  linked_tx t.receipt

theorem at_11e8a5 {m} (t : Text m) : fetch m 0x11e8a5 = some (.status, 2) := by
  linked_tx t.receipt

theorem at_11e8a7 {m} (t : Text m) : fetch m 0x11e8a7 = some (.input, 1) := by
  linked_tx t.receipt

theorem at_11e8a8 {m} (t : Text m) : fetch m 0x11e8a8 = some (.testError, 2) := by
  linked_tx t.receipt

theorem at_11e8aa {m} (t : Text m) : fetch m 0x11e8aa = some (.je true 20, 2) := by
  linked_tx t.receipt

theorem at_11e8ac {m} (t : Text m) : fetch m 0x11e8ac = some (.jmp true 309, 5) := by
  linked_tx t.receipt

theorem at_11e8b1 {m} (t : Text m) : fetch m 0x11e8b1 = some (.bumpDI, 4) := by
  linked_tx t.receipt

theorem at_11e8b5 {m} (t : Text m) : fetch m 0x11e8b5 = some (.data, 3) := by
  linked_tx t.receipt

theorem at_11e8b8 {m} (t : Text m) : fetch m 0x11e8b8 = some (.loadDI, 4) := by
  linked_tx t.receipt

theorem at_11e8bc {m} (t : Text m) : fetch m 0x11e8bc = some (.output, 1) := by
  linked_tx t.receipt

theorem at_11e8bd {m} (t : Text m) : fetch m 0x11e8bd = some (.endNumber, 7) := by
  linked_tx t.receipt

theorem at_11e8c4 {m} (t : Text m) : fetch m 0x11e8c4 = some (.jne true 59, 2) := by
  linked_tx t.receipt

theorem at_11e8c6 {m} (t : Text m) : fetch m 0x11e8c6 = some (.limit, 5) := by
  linked_tx t.response

theorem at_11e8cb {m} (t : Text m) : fetch m 0x11e8cb = some (.jmp false 16, 2) := by
  linked_tx t.response

theorem at_11e8cd {m} (t : Text m) : fetch m 0x11e8cd = some (.nop, 3) := by
  linked_tx t.response

theorem at_11e8d0 {m} (t : Text m) : fetch m 0x11e8d0 = some (.testTx, 2) := by
  linked_tx t.response

theorem at_11e8d2 {m} (t : Text m) : fetch m 0x11e8d2 = some (.jne false 21, 2) := by
  linked_tx t.response

theorem at_11e8d4 {m} (t : Text m) : fetch m 0x11e8d4 = some (.dec, 3) := by
  linked_tx t.response

theorem at_11e8d7 {m} (t : Text m) : fetch m 0x11e8d7 = some (.je true 353, 6) := by
  linked_tx t.response

theorem at_11e8dd {m} (t : Text m) : fetch m 0x11e8dd = some (.status, 2) := by
  linked_tx t.response

theorem at_11e8df {m} (t : Text m) : fetch m 0x11e8df = some (.input, 1) := by
  linked_tx t.response

theorem at_11e8e0 {m} (t : Text m) : fetch m 0x11e8e0 = some (.testError, 2) := by
  linked_tx t.response

theorem at_11e8e2 {m} (t : Text m) : fetch m 0x11e8e2 = some (.je true 20, 2) := by
  linked_tx t.response

theorem at_11e8e4 {m} (t : Text m) : fetch m 0x11e8e4 = some (.jmp true 365, 5) := by
  linked_tx t.response

theorem at_11e8e9 {m} (t : Text m) : fetch m 0x11e8e9 = some (.owner, 2) := by
  linked_tx t.response

theorem at_11e8eb {m} (t : Text m) : fetch m 0x11e8eb = some (.data, 3) := by
  linked_tx t.response

theorem at_11e8ee {m} (t : Text m) : fetch m 0x11e8ee = some (.output, 1) := by
  linked_tx t.response

theorem at_11e8ef {m} (t : Text m) : fetch m 0x11e8ef = some (.limit, 5) := by
  linked_tx t.response

theorem at_11e8f4 {m} (t : Text m) : fetch m 0x11e8f4 = some (.jmp false 23, 2) := by
  linked_tx t.response

theorem at_11e8f6 {m} (t : Text m) : fetch m 0x11e8f6 = some (.nop, 10) := by
  linked_tx t.response

theorem at_11e900 {m} (t : Text m) : fetch m 0x11e900 = some (.testTx, 2) := by
  linked_tx t.response

theorem at_11e902 {m} (t : Text m) : fetch m 0x11e902 = some (.jne false 21, 2) := by
  linked_tx t.response

theorem at_11e904 {m} (t : Text m) : fetch m 0x11e904 = some (.dec, 3) := by
  linked_tx t.response

theorem at_11e907 {m} (t : Text m) : fetch m 0x11e907 = some (.je true 401, 6) := by
  linked_tx t.response

theorem at_11e90d {m} (t : Text m) : fetch m 0x11e90d = some (.status, 2) := by
  linked_tx t.response

theorem at_11e90f {m} (t : Text m) : fetch m 0x11e90f = some (.input, 1) := by
  linked_tx t.response

theorem at_11e910 {m} (t : Text m) : fetch m 0x11e910 = some (.testError, 2) := by
  linked_tx t.response

theorem at_11e912 {m} (t : Text m) : fetch m 0x11e912 = some (.je true 20, 2) := by
  linked_tx t.response

theorem at_11e914 {m} (t : Text m) : fetch m 0x11e914 = some (.jmp true 413, 5) := by
  linked_tx t.response

theorem at_11e919 {m} (t : Text m) : fetch m 0x11e919 = some (.tag, 2) := by
  linked_tx t.response

theorem at_11e91b {m} (t : Text m) : fetch m 0x11e91b = some (.data, 3) := by
  linked_tx t.response

theorem at_11e91e {m} (t : Text m) : fetch m 0x11e91e = some (.output, 1) := by
  linked_tx t.response

theorem at_11e91f {m} (t : Text m) : fetch m 0x11e91f = some (.limit, 5) := by
  linked_tx t.response

theorem at_11e924 {m} (t : Text m) : fetch m 0x11e924 = some (.jmp false 23, 2) := by
  linked_tx t.response

theorem at_11e926 {m} (t : Text m) : fetch m 0x11e926 = some (.nop, 10) := by
  linked_tx t.response

theorem at_11e930 {m} (t : Text m) : fetch m 0x11e930 = some (.testTx, 2) := by
  linked_tx t.response

theorem at_11e932 {m} (t : Text m) : fetch m 0x11e932 = some (.jne false 21, 2) := by
  linked_tx t.response

theorem at_11e934 {m} (t : Text m) : fetch m 0x11e934 = some (.dec, 3) := by
  linked_tx t.response

theorem at_11e937 {m} (t : Text m) : fetch m 0x11e937 = some (.je true 449, 6) := by
  linked_tx t.response

theorem at_11e93d {m} (t : Text m) : fetch m 0x11e93d = some (.status, 2) := by
  linked_tx t.response

theorem at_11e93f {m} (t : Text m) : fetch m 0x11e93f = some (.input, 1) := by
  linked_tx t.response

theorem at_11e940 {m} (t : Text m) : fetch m 0x11e940 = some (.testError, 2) := by
  linked_tx t.response

theorem at_11e942 {m} (t : Text m) : fetch m 0x11e942 = some (.je true 20, 2) := by
  linked_tx t.response

theorem at_11e944 {m} (t : Text m) : fetch m 0x11e944 = some (.jmp true 461, 5) := by
  linked_tx t.response

theorem at_11e949 {m} (t : Text m) : fetch m 0x11e949 = some (.value, 3) := by
  linked_tx t.response

theorem at_11e94c {m} (t : Text m) : fetch m 0x11e94c = some (.data, 3) := by
  linked_tx t.response

theorem at_11e94f {m} (t : Text m) : fetch m 0x11e94f = some (.output, 1) := by
  linked_tx t.response

theorem at_11e950 {m} (t : Text m) : fetch m 0x11e950 = some (.index, 3) := by
  linked_tx t.ledger

theorem at_11e953 {m} (t : Text m) : fetch m 0x11e953 = some (.shift, 4) := by
  linked_tx t.ledger

theorem at_11e957 {m} (t : Text m) : fetch m 0x11e957 = some (.epoch, 7) := by
  linked_tx t.ledger

theorem at_11e95e {m} (t : Text m) : fetch m 0x11e95e = some (.endEpoch, 7) := by
  linked_tx t.ledger

theorem at_11e965 {m} (t : Text m) : fetch m 0x11e965 = some (.limitDI, 5) := by
  linked_tx t.ledger

theorem at_11e96a {m} (t : Text m) : fetch m 0x11e96a = some (.jmp false 17, 2) := by
  linked_tx t.ledger

theorem at_11e96c {m} (t : Text m) : fetch m 0x11e96c = some (.nop, 4) := by
  linked_tx t.ledger

theorem at_11e970 {m} (t : Text m) : fetch m 0x11e970 = some (.testTx, 2) := by
  linked_tx t.ledger

theorem at_11e972 {m} (t : Text m) : fetch m 0x11e972 = some (.jne false 75, 2) := by
  linked_tx t.ledger

theorem at_11e974 {m} (t : Text m) : fetch m 0x11e974 = some (.decDI, 3) := by
  linked_tx t.ledger

theorem at_11e977 {m} (t : Text m) : fetch m 0x11e977 = some (.je true 513, 6) := by
  linked_tx t.ledger

theorem at_11e97d {m} (t : Text m) : fetch m 0x11e97d = some (.status, 2) := by
  linked_tx t.ledger

theorem at_11e97f {m} (t : Text m) : fetch m 0x11e97f = some (.input, 1) := by
  linked_tx t.ledger

theorem at_11e980 {m} (t : Text m) : fetch m 0x11e980 = some (.testError, 2) := by
  linked_tx t.ledger

theorem at_11e982 {m} (t : Text m) : fetch m 0x11e982 = some (.je true 20, 2) := by
  linked_tx t.ledger

theorem at_11e984 {m} (t : Text m) : fetch m 0x11e984 = some (.jmp true 525, 5) := by
  linked_tx t.ledger

theorem at_11e9bf {m} (t : Text m) : fetch m 0x11e9bf = some (.bumpSI, 4) := by
  linked_tx t.balance

theorem at_11e9c3 {m} (t : Text m) : fetch m 0x11e9c3 = some (.data, 3) := by
  linked_tx t.balance

theorem at_11e9c6 {m} (t : Text m) : fetch m 0x11e9c6 = some (.loadSI, 4) := by
  linked_tx t.balance

theorem at_11e9ca {m} (t : Text m) : fetch m 0x11e9ca = some (.output, 1) := by
  linked_tx t.balance

theorem at_11e9cb {m} (t : Text m) : fetch m 0x11e9cb = some (.compare8, 3) := by
  linked_tx t.balance

theorem at_11e9ce {m} (t : Text m) : fetch m 0x11e9ce = some (.jne true 107, 2) := by
  linked_tx t.balance

theorem at_11e9d0 {m} (t : Text m) : fetch m 0x11e9d0 = some (.fuel, 7) := by
  linked_tx t.balance

theorem at_11e9d7 {m} (t : Text m) : fetch m 0x11e9d7 = some (.endFuel, 7) := by
  linked_tx t.balance

theorem at_11e9de {m} (t : Text m) : fetch m 0x11e9de = some (.limit, 5) := by
  linked_tx t.balance

theorem at_11e9e3 {m} (t : Text m) : fetch m 0x11e9e3 = some (.jmp false 16, 2) := by
  linked_tx t.balance

theorem at_11e9e5 {m} (t : Text m) : fetch m 0x11e9e5 = some (.nop, 3) := by
  linked_tx t.balance

theorem at_11e9e8 {m} (t : Text m) : fetch m 0x11e9e8 = some (.testTx, 2) := by
  linked_tx t.balance

theorem at_11e9ea {m} (t : Text m) : fetch m 0x11e9ea = some (.jne false 52, 2) := by
  linked_tx t.balance

theorem at_11e9ec {m} (t : Text m) : fetch m 0x11e9ec = some (.dec, 3) := by
  linked_tx t.balance

theorem at_11e9ef {m} (t : Text m) : fetch m 0x11e9ef = some (.je true 633, 6) := by
  linked_tx t.balance

theorem at_11e9f5 {m} (t : Text m) : fetch m 0x11e9f5 = some (.status, 2) := by
  linked_tx t.balance

theorem at_11e9f7 {m} (t : Text m) : fetch m 0x11e9f7 = some (.input, 1) := by
  linked_tx t.balance

theorem at_11e9f8 {m} (t : Text m) : fetch m 0x11e9f8 = some (.testError, 2) := by
  linked_tx t.balance

theorem at_11e9fa {m} (t : Text m) : fetch m 0x11e9fa = some (.je true 20, 2) := by
  linked_tx t.balance

theorem at_11e9fc {m} (t : Text m) : fetch m 0x11e9fc = some (.jmp true 645, 5) := by
  linked_tx t.balance

theorem at_11ea20 {m} (t : Text m) : fetch m 0x11ea20 = some (.bumpSI, 4) := by
  linked_tx t.finish

theorem at_11ea24 {m} (t : Text m) : fetch m 0x11ea24 = some (.data, 3) := by
  linked_tx t.finish

theorem at_11ea27 {m} (t : Text m) : fetch m 0x11ea27 = some (.loadSI, 4) := by
  linked_tx t.finish

theorem at_11ea2b {m} (t : Text m) : fetch m 0x11ea2b = some (.output, 1) := by
  linked_tx t.finish

theorem at_11ea2c {m} (t : Text m) : fetch m 0x11ea2c = some (.compareDI, 3) := by
  linked_tx t.finish

theorem at_11ea2f {m} (t : Text m) : fetch m 0x11ea2f = some (.jne true 83, 2) := by
  linked_tx t.finish

#print axioms at_11e867
#print axioms at_11e97f
#print axioms at_11ea2f

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
