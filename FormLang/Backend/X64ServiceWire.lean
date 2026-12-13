import FormLang.Backend.X64Receipt
import FormLang.Backend.X64GuestResume

/-!
# The exact successful response oracle for a pair of resumed bodies

The two executions start at the first body instruction, with restored user
translations, registers and flags at interruptions as required by ResumeAt.
The reporting slice assumes stable job aliases and the specified A,B order.
This is not a proof of interrupt entry, UART delivery or process progress.
-/
namespace FormLang.Backend.X64.ServiceWire
open Sys KService KBootPages PairedService Guest

/-- Preserve the distinction between an invalid instruction and a malformed
request. Only the former may produce a terminal wire frame. -/
def value : Response → Option (Option UInt8)
  | .result v => some (some v)
  | .invalid => some none
  | _ => none

def oracle (image : ByteArray) : Option Receipt.Bytes := do
  guard (Receipt.accept image)
  let a ← (predict image .a).bind value
  let b ← (predict image .b).bind value
  Receipt.linkedPair image a b

set_option maxRecDepth 4096 in
theorem wire {image a b} (ok : Receipt.accept image)
    (ha : (predict image .a).bind value = some a)
    (hb : (predict image .b).bind value = some b) :
    oracle image = some (Receipt.transcript a b) ∧
    (oracle image).bind Receipt.readPair = some (a,b) := by
  have h : oracle image = Receipt.linkedPair image a b := by
    unfold oracle
    rw [ha,hb]
    simp [guard,ok]
  rw [h]
  exact Receipt.checked_pair ok a b

/-- On both resumed paths the complete wire is fixed by the returned
registers. Initial epoch, owner, scheduling history and scratch may differ. -/
theorem resumed {image qa qb x y u v k n} (ok : Receipt.accept image)
    (ha : Input image .a qa) (hb : Input image .b qb)
    (ea : Low.Entry image .a qa x) (eb : Low.Entry image .b qb u)
    (ra : Resume.Trace .a qa.code.length 0 x Low.stop y k)
    (rb : Resume.Trace .b qb.code.length 0 u Low.stop v n) :
    ∃ a b, value (Low.reply y) = some a ∧ value (Low.reply v) = some b ∧
      oracle image = some (Receipt.transcript a b) ∧
      (oracle image).bind Receipt.readPair = some (a,b) := by
  have left := (Resume.every_return ha ea ra).2.2.1
  have right := (Resume.every_return hb eb rb).2.2.1
  have replies (s : XSt) : ∃ r, value (Low.reply s) = some r := by
    unfold Low.reply; split <;> exact ⟨_,rfl⟩
  obtain ⟨a,f⟩ := replies y
  obtain ⟨b,g⟩ := replies v
  exact ⟨a,b,f,g,wire ok (by rw [left]; exact f) (by rw [right]; exact g)⟩

end FormLang.Backend.X64.ServiceWire
