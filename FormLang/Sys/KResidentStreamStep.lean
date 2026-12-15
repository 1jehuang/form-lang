import FormLang.Sys.KResident

/-!
# One message of the resident predictor

These are the pure decisions in `scripts/kernel/Predict.lean`. The private
pipe supplies a complete body after checking its u16 length against the
appropriate limit. Neither acknowledgements nor future batches are inputs.
-/
namespace FormLang.Sys.KResident.Stream

def headerLimit := 10 + 16 * 16
def batchLimit := 2 + 16 * 270

def header? (bs : Bytes) : Option Header := do
  let some (h, []) := readHeader bs | none
  return h

inductive Step where
  | stop
  | turn (t : Turn)

def step? (h : Header) (s : State) (bs : Bytes) : Option Step := do
  if bs == [0,0] then return .stop
  let some (b, []) := readBatch h s bs | none
  return .turn (play s b)

end FormLang.Sys.KResident.Stream
