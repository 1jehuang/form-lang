import FormLang.Sys.KServiceDeviceImage

/-! Deterministic differential-test stream. Each `init` starts a fresh device
with empty slots. Each event is immediately followed by its post-state. -/
open FormLang.Sys KService KServiceABI KServiceMailbox

private def showWords (w : Words) : String :=
  s!"{w.slots} {w.aSlots} {w.bSlots} {w.aEpoch} {w.aFuel} {w.bEpoch} {w.bFuel} {w.turn.toNat}"

private def showSlot : Slot → String
  | .empty => "0 0 0"
  | .pending (.packet ..) => "1 0 0"
  | .pending .overflow => "2 0 0"
  | .ready (tag, value) => s!"3 {tag} {value}"

private def showEvent : Event → String
  | .poll => "poll"
  | .release i n => s!"release {i.toNat} {n}"
  | .offer i .overflow => s!"offer {i.toNat} 269"
  | .offer i (.packet bs _) =>
    String.intercalate " " (s!"offer {i.toNat} {bs.length}" :: bs.map toString)

private def packet (bs : List UInt8) : Input :=
  if h : bs.length ≤ 268 then .packet bs h else .overflow

private def sample (i : Bool) (epoch : UInt64) (n : Nat) : Input :=
  let q : Request := ⟨i.toNat, epoch.toNat, UInt8.ofNat (41 + 37*n), [1], false⟩
  match n % 12 with
  | 0 => packet (Wire.encode {q with code := List.replicate 256 1})
  | 1 => packet (Wire.encode q)
  | 2 => packet (Wire.encode {q with cancel := true, code := []})
  | 3 => .overflow
  | 4 => packet []
  | 5 => packet (Wire.encode {q with code := [255, 1]})
  | 6 => packet (Wire.encode {q with epoch := q.epoch - 1})
  | 7 => packet (Wire.encode q).dropLast
  | 8 => packet (Wire.encode {q with code := [2]})
  | 9 => packet ((Wire.encode q).set 8 2)
  | 10 => packet (Wire.encode {q with code := []})
  | _ => packet (Wire.encode q ++ [0])

private def history (images : Option IO.FS.Handle) (w : Words) (rounds : Nat) : IO Unit := do
  IO.println s!"init {showWords w}"
  let mut d : Device := ⟨w, .empty, .empty⟩
  for n in [:rounds] do
    let a := sample false d.words.aEpoch n
    let b := sample true d.words.bEpoch (5*n + 1)
    let i := n % 2 == 1
    let old := ticket d i
    -- Race a second offer against pending and ready slots. Keep the first
    -- reply across peer service, then try the pre-service ticket before reuse.
    let events : List Event := [
      .offer false a, .offer true b, .offer i .overflow, .release i old,
      .poll, .offer w.turn (packet []), .poll, .release i old, .poll,
      .release (!i) (ticket d (!i) - 1), .release i (old - 1), .poll]
    for e in events do
      IO.println (showEvent e)
      d := act d e
      if let some out := images then
        out.write (KServiceDeviceImage.encode d).toByteArray
      IO.println s!"state {showWords d.words} {showSlot d.a} {showSlot d.b}"

def main (args : List String) : IO Unit := do
  let images ← match args with
    | [] => pure none
    | [path] => some <$> IO.FS.Handle.mk path .write
    | _ => throw (IO.userError "expected at most one image output path")
  -- Long reuse history, then per-channel exhaustion and global exhaustion.
  history images ⟨192,96,96,0,4096,0,4096,false⟩ 97
  history images ⟨24,3,18,2^64-2,256,0,1,true⟩ 19
  history images ⟨5,8,8,0,255,2^64-1,256,false⟩ 5
