import FormLang.Architecture.ServicePilotMailbox
import FormLang.Architecture.ServicePilotMailWindow

/-!
# Bounded mailbox regressions

The inputs follow `scripts/proof-witness/native/boot_cases.c` and the two
six-packet cases in `scripts/proof-witness/serial_pilot.py`, plus a window
with six invocations. These are logical event traces, not proofs of those
programs or their compilation.
-/
namespace FormLang.Architecture.ServicePilotMailExamples
open Sys.KService Sys.KServiceMailbox
open Sys.KServiceABI (Words advance decode mail unpack)
open Sys.KServiceSession (Frame)
open Sys.KServiceWindow (Packet)
open ServicePilotMailWindow (events)
open ServicePilotMailbox (replies calls)

/-- The wire carries no owner. The offer channel supplies it on decode. -/
private def packet (epoch : UInt8) (input : UInt8) (code : List UInt8)
    (cancel : Bool := false) (bound : code.length ≤ 256 := by decide +kernel) : Packet :=
  let q : Request := ⟨0,epoch.toNat,input,code,cancel⟩
  ⟨Wire.encode q, Wire.packet_bound (Wire.decode_encode q
    ⟨Nat.lt_trans epoch.toNat_lt (by decide),bound⟩)⟩

private def truncate (p : Packet) : Packet :=
  ⟨p.val.dropLast, by rw [List.length_dropLast]; exact Nat.le_trans (Nat.sub_le _ _) p.property⟩

private def inc := packet 0 41 [1]

private def offer (i : Bool) (p : Packet) : Event := .offer i (.packet p.val p.property)

/-- Try the stale ticket and an oversized offer before the matching release. -/
private def finish (i : Bool) (old : UInt64) : List Event :=
  [.poll, .release i old, .offer i .overflow, .release i (old - 1)]

def boot : Device := ⟨⟨9,5,4,0,258,0,2,false⟩,.empty,.empty⟩

/-- Both overflow sizes map to the same ABI input. The final poll is idle. -/
def embedded : List Event :=
  let dec := packet 0 0 [2]
  let cancel := packet 1 0 [1] true
  let invalid := packet 1 0 (List.replicate 255 0 ++ [255])
  [offer false inc, offer true dec, offer false dec] ++ finish false 5 ++ finish true 4 ++
    [offer false inc, offer true (truncate cancel)] ++ finish false 4 ++ finish true 3 ++
    [offer false invalid] ++ finish false 3 ++
    [offer false (packet 2 41 [1])] ++ finish false 2 ++
    [offer true cancel] ++ finish true 2 ++
    [.offer false .overflow, .offer true .overflow] ++ finish false 1 ++ finish true 1 ++ [.poll]

def serial : Words := ⟨6,6,0,0,512,0,0,false⟩

/-- `CASES`: replay and truncation do not spend the epoch used by the invalid opcode. -/
def regular : List Packet :=
  [inc, inc, truncate (packet 1 41 [1]), packet 1 0 [255], packet 2 0 [2], packet 3 0 [] true]

private def full (epoch : UInt8) (cancel : Bool := false) :=
  packet epoch 41 (List.replicate 256 1) cancel

/-- `MAX_CASES`: two full programs exhaust fuel, but cancellation remains possible. -/
def maximum : List Packet := [full 0, full 1, full 2, full 2 true, full 2, full 3 true]

/-- The two full programs spend all 512 bytes of fuel. At zero fuel each
empty program still invokes the guest, returns its input unchanged and
consumes one epoch and one slot of both global and channel credit. -/
def allSix : List Packet :=
  [full 0, full 1, packet 2 0 [], packet 3 255 [], packet 4 17 [], packet 5 42 []]

/- For the 256-byte programs, avoid a fresh list traversal per indexed fetch.
Only the answer needs this shortcut. Scheduling and retained words still
come from the original ABI advance. -/
private def linear : Engine := fun x bs =>
  (bs.foldlM (fun a b => Sys.KGuest.step a b.toNat) x.toNat).map UInt8.ofNat

private theorem linear_eq : linear = Sys.KInvoke.engine := by
  have walk (m : Nat → Nat) (bs : List UInt8) (a p : Nat)
      (loads : ∀ i, m (p+i) = Sys.KInvoke.loadCode bs i) :
      bs.foldlM (fun v b => Sys.KGuest.step v b.toNat) a =
        Sys.KGuest.interpret m a p bs.length bs.length := by
    induction bs generalizing a p with
    | nil => rfl
    | cons b bs ih =>
      have head : m p = b.toNat := loads 0
      rw [List.foldlM_cons, List.length_cons, Sys.KGuest.interpret, head]
      cases Sys.KGuest.step a b.toNat with
      | none => rfl
      | some v =>
        apply ih v (p+1)
        intro i
        rw [show p+1+i = p+(i+1) by omega]
        exact loads (i+1)
  funext x bs
  unfold linear Sys.KInvoke.engine
  rw [walk (Sys.KInvoke.loadCode bs) bs x.toNat 0 (by simp)]

private def answer (s : Bank) (f : Frame) : Response :=
  (match f.decode with
   | none => (Response.rejected,s)
   | some q => applyOne linear s q).1

private def receipts (d : Device) : List Event → List (Nat × Response)
  | [] => []
  | .poll :: es =>
    let rest := receipts (service d) es
    match advance d.words (inbox d) with
    | none => rest
    | some (i,_,_) =>
      let f : Frame := ⟨i.toNat,(mail (inbox d) i).getD []⟩
      let r := answer (unpack d.words).state.bank f
      (i.toNat,r) :: rest
  | e :: es => receipts (act d e) es

private theorem receipts_eq (d : Device) (es : List Event) :
    committedReceipts d es = receipts d es := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | offer i x => exact ih (act d (.offer i x))
    | release i n => exact ih (act d (.release i n))
    | poll =>
      rw [committedReceipts, committed, receipts]
      change ((do
        let (i,p,_) ← advance d.words (inbox d)
        let bs ← mail (inbox d) i
        let r ← decode p
        return (Frame.mk i.toNat bs,r) : Option (Frame × Response)).toList ++
          committed (service d) es).map (fun p => (p.1.owner,p.2)) = _
      cases h : advance d.words (inbox d) with
      | none => exact ih (service d)
      | some v =>
        obtain ⟨i,p,t⟩ := v
        obtain ⟨r,word,tick⟩ := Sys.KServiceABI.exact_step h
        obtain ⟨_,bs,src,ok⟩ := Sys.KServiceArbiter.delivers tick
        have eq : r = answer (unpack d.words).state.bank ⟨i.toNat,bs⟩ := by
          rw [answer,linear_eq]
          exact congrArg Prod.fst (Sys.KServicePump.correct ok).2.refines
        simp [src,word,← eq]
        exact ih (service d)

theorem embedded_receipts : committedReceipts boot embedded =
    [(0,.result 42), (1,.result 255), (0,.rejected), (1,.rejected), (0,.invalid),
     (0,.result 42), (1,.cancelled), (0,.rejected), (1,.rejected)] := by
  rw [receipts_eq]
  decide +kernel

theorem regular_receipts : committedReceipts ⟨serial,.empty,.empty⟩ (events serial regular) =
    [(0,.result 42), (0,.rejected), (0,.rejected), (0,.invalid), (0,.result 255),
     (0,.cancelled)] := by
  rw [receipts_eq]
  decide +kernel

theorem maximum_receipts : committedReceipts ⟨serial,.empty,.empty⟩ (events serial maximum) =
    [(0,.result 41), (0,.result 41), (0,.rejected), (0,.cancelled), (0,.rejected),
     (0,.cancelled)] := by
  rw [receipts_eq]
  decide +kernel

theorem allSix_receipts : committedReceipts ⟨serial,.empty,.empty⟩ (events serial allSix) =
    [(0,.result 41), (0,.result 41), (0,.result 0), (0,.result 255), (0,.result 17),
     (0,.result 42)] := by
  rw [receipts_eq]
  decide +kernel

/- Project from the certified receipts rather than running the programs again. -/
private theorem from_receipts (d : Device) (es : List Event) :
    replies d es = ((committedReceipts d es).map Prod.snd).filter ServicePilotMailAdmission.invoked := by
  rw [committedReceipts, List.map_map, List.filter_map]
  rfl

private theorem count (d : Device) (es : List Event) :
    (calls d es).length = (replies d es).length := by
  rw [(ServicePilotMailbox.ordered d es).2, List.length_map]

theorem embedded_replies : replies boot embedded =
    [.result 42,.result 255,.invalid,.result 42] := by
  rw [from_receipts, embedded_receipts]; rfl

theorem regular_replies : replies ⟨serial,.empty,.empty⟩ (events serial regular) =
    [.result 42,.invalid,.result 255] := by
  rw [from_receipts, regular_receipts]; rfl

theorem maximum_replies : replies ⟨serial,.empty,.empty⟩ (events serial maximum) =
    [.result 41,.result 41] := by
  rw [from_receipts, maximum_receipts]; rfl

theorem allSix_replies : replies ⟨serial,.empty,.empty⟩ (events serial allSix) =
    [.result 41,.result 41,.result 0,.result 255,.result 17,.result 42] := by
  rw [from_receipts, allSix_receipts]; rfl

theorem embedded_calls : (calls boot embedded).length = 4 := by
  rw [count, embedded_replies]; rfl

theorem regular_calls : (calls ⟨serial,.empty,.empty⟩ (events serial regular)).length = 3 := by
  rw [count, regular_replies]; rfl

theorem maximum_calls : (calls ⟨serial,.empty,.empty⟩ (events serial maximum)).length = 2 := by
  rw [count, maximum_replies]; rfl

theorem allSix_calls : (calls ⟨serial,.empty,.empty⟩ (events serial allSix)).length = 6 := by
  rw [count, allSix_replies]; rfl

/-- The final echo clears the mailbox. Channel A reaches epoch six with
no fuel or credits left, and channel B's account is unchanged. -/
theorem allSix_final : (events serial allSix).foldl act ⟨serial,.empty,.empty⟩ =
    ⟨⟨0,0,0,6,0,0,0,true⟩,.empty,.empty⟩ := by
  have six : allSix.length ≤ 6 := by decide
  have small : serial.aSlots.toNat ≤ 256 := by decide
  obtain ⟨_,_,win,_⟩ := Sys.KServiceWindow.complete serial allSix six six small
  have cleared := (ServicePilotMailWindow.realizes win six six small).1
  refine cleared.trans (congrArg (fun w => Device.mk w .empty .empty) ?_)
  exact (congrArg Device.words cleared).symm.trans (by decide +kernel)

#print axioms embedded_receipts
#print axioms regular_receipts
#print axioms maximum_receipts
#print axioms allSix_receipts
#print axioms embedded_replies
#print axioms regular_replies
#print axioms maximum_replies
#print axioms allSix_replies
#print axioms embedded_calls
#print axioms regular_calls
#print axioms maximum_calls
#print axioms allSix_calls
#print axioms allSix_final

end FormLang.Architecture.ServicePilotMailExamples
