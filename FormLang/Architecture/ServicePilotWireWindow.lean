import FormLang.Architecture.ServicePilotBootWindow

/-! Exact stop-and-wait traffic for a completed pilot window. The input
is the sequence of bytes **received** from the single trusted channel, not
a claim that a whole future conversation was buffered by hardware. The
parser determines lengths, commits and echo checks, with no success oracle.
A rejected exchange has no continuation here. In particular, rejection
after a commit does not mean the debit is rolled back. -/
namespace FormLang.Architecture.ServicePilotWireWindow
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceFraming (frame receive)
open Sys.KServiceWindow (Packet Window ready reply transfers)
open Sys.KServiceAckWire (serial echo)

abbrev Bytes := List UInt8

inductive Block where
  | tx (data : Bytes)
  | rx (data : Bytes)

def Block.data : Block → Bytes
  | .tx bs | .rx bs => bs

def volume (log : List Block) := (log.map fun b => b.data.length).sum

structure Dialog where
  words : Words
  unread : Bytes
  log : List Block

def framed (p : Packet) := frame p.val p.property

/-- The final byte here is consumed only after the reply is emitted on
success. An oversized length, short body or missing echo cannot succeed. -/
def split (bs : Bytes) : Option (Packet × UInt8 × Bytes) :=
  match receive bs with
  | some (.packet payload h, e :: rest) => some (⟨payload,h⟩,e,rest)
  | _ => none

theorem split_iff {bs : Bytes} {p : Packet} {e : UInt8} {rest : Bytes} :
    split bs = some (p,e,rest) ↔ bs = framed p ++ e :: rest := by
  constructor
  · intro ok
    match bs with
    | [] | [_] => contradiction
    | lo :: hi :: more =>
      simp only [split,receive] at ok
      split at ok
      · rename_i parsed
        cases ok
        split at parsed
        · split at parsed
          · rename_i full
            simp only [Option.some.injEq,Prod.mk.injEq,Sys.KServiceABI.Input.packet.injEq] at parsed
            obtain ⟨rfl,h⟩ := parsed
            have join := List.take_append_drop (Sys.KServiceFraming.size lo hi) more
            rw [h] at join
            simp only [framed,frame,List.cons_append,full,join,List.cons.injEq,and_true]
            simp only [← UInt8.toNat_inj,UInt8.toNat_ofNat',Sys.KServiceFraming.size]
            have := lo.toNat_lt
            have := hi.toNat_lt
            omega
          · contradiction
        · cases parsed
      · contradiction
  · intro eq
    rw [eq,split,framed,Sys.KServiceFraming.roundtrip]

/-- This is a completed-trace projection, not an implementation that waits
for an echo before replying. Every successful iteration logs the read, the
three reply bytes, then the matching echo, in that order. -/
def loop : Nat → Words → Bytes → Option Dialog
  | 0, w, bs => some ⟨w,bs,[]⟩
  | n+1, w, bs => do
    let (p,e,rest) ← split bs
    let msg ← serial (ready w p) false
    let d ← echo (ready w p) false e
    let out ← loop n d.words rest
    return {out with log := .rx (framed p) :: .tx msg :: .rx [e] :: out.log}

def peer : Nat → List Packet → Bytes
  | _, [] => []
  | c, p :: ps => framed p ++ (c-1).toUInt8 :: peer (c-1) ps

def traffic : Nat → List Packet → List (Nat × Response) → List Block
  | c, p :: ps, (_,r) :: rs =>
    let e := (c-1).toUInt8
    .rx (framed p) :: .tx (reply r e) :: .rx [e] :: traffic (c-1) ps rs
  | _, _, _ => []

variable {w u : Words} {ps : List Packet} {rs : List (Nat × Response)}
  {n : Nat} {bs : Bytes} {d : Dialog}

private theorem debit {p : Packet} {r : Response} {t : Words}
    (out : serial (ready w p) false = some (reply r t.aSlots.toUInt8))
    (ack : echo (ready w p) false t.aSlots.toUInt8 = some ⟨t,.empty,.empty⟩)
    (room : 0 < w.slots.toNat) (credit : 0 < w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    t.slots.toNat + 1 = w.slots.toNat ∧ t.aSlots.toNat + 1 = w.aSlots.toNat := by
  have one : Window w [p] [(0,r)] t := .cons out ack (.nil _)
  obtain ⟨_,_,other,_,g,a,_⟩ := Sys.KServiceWindow.complete w [p] room credit small
  obtain ⟨_,rfl⟩ := one.unique other
  exact ⟨g,a⟩

private theorem step {p : Packet} {r : Response} {t : Words} {e : UInt8} {rest : Bytes}
    (seg : split bs = some (p,e,rest))
    (out : serial (ready w p) false = some (reply r t.aSlots.toUInt8))
    (ack : echo (ready w p) false t.aSlots.toUInt8 = some ⟨t,.empty,.empty⟩) :
    loop (n+1) w bs = if e = t.aSlots.toUInt8 then
      (loop n t rest).map fun a =>
        {a with log := .rx (framed p) :: .tx (reply r e) :: .rx [e] :: a.log} else none := by
  rw [loop,seg]
  by_cases eq : e = t.aSlots.toUInt8
  · subst e
    simp only [Option.bind_eq_bind,Option.bind,out,ack,ite_true]
    cases loop n t rest <;> rfl
  · have bad := Sys.KServiceWindow.binding out e
    rw [ite_eq_right eq] at bad
    simp only [Option.bind_eq_bind,Option.bind,out,bad,ite_eq_right eq]

theorem complete (win : Window w ps rs u) (room : ps.length ≤ w.slots.toNat)
    (credit : ps.length ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) (suffix : Bytes) :
    loop ps.length w (peer w.aSlots.toNat ps ++ suffix) =
      some ⟨u,suffix,traffic w.aSlots.toNat ps rs⟩ := by
  induction win with
  | nil => rfl
  | @cons w p r t ps rs u out ack _ ih =>
    simp only [List.length_cons] at room credit
    obtain ⟨g,a⟩ := debit out ack (by omega) (by omega) small
    have eq : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
    rw [List.length_cons,peer,traffic,List.append_assoc,List.cons_append,eq]
    rw [step (split_iff.mpr rfl) out ack]
    rw [ite_eq_left (show t.aSlots.toNat.toUInt8 = t.aSlots.toUInt8 from rfl),ih (by omega) (by omega) (by omega)]
    rfl

theorem sound (ok : loop n w bs = some d) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    ∃ ps rs, ps.length = n ∧ Window w ps rs d.words ∧ bs = peer w.aSlots.toNat ps ++ d.unread ∧
      d.log = traffic w.aSlots.toNat ps rs := by
  induction n generalizing w bs d with
  | zero => cases ok; exact ⟨[],[],rfl,.nil _,rfl,rfl⟩
  | succ n ih =>
    cases h : split bs with
    | none => rw [loop,h] at ok; contradiction
    | some triple =>
      obtain ⟨p,e,rest⟩ := triple
      obtain ⟨_,_,one,_⟩ := Sys.KServiceWindow.complete w [p] (by simp; omega) (by simp; omega) small
      cases one with
      | @cons _ _ r t _ _ _ out ack _ =>
        obtain ⟨g,a⟩ := debit out ack (by omega) (by omega) small
        rw [step h out ack] at ok
        split at ok
        · next eq =>
          subst e
          obtain ⟨z,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
          obtain ⟨ps,rs,len,win,src,log⟩ := ih tail (by omega) (by omega) (by omega)
          have eq : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
          exact ⟨p::ps,(0,r)::rs,by rw [List.length_cons,len],.cons out ack win,
            by rw [split_iff.mp h,src,peer,eq,List.append_assoc,List.cons_append]; rfl,
            by simp only [traffic,eq,log]; rfl⟩
        · contradiction

theorem volume_eq (win : Window w ps rs u) (c : Nat) :
    volume (traffic c ps rs) = transfers ps := by
  induction win generalizing c with
  | nil => rfl
  | cons _ _ _ ih =>
    specialize ih (c-1)
    simp only [traffic,volume,List.map_cons,List.sum_cons,Block.data,framed,reply,
      transfers,List.length_cons,List.length_nil] at ih ⊢
    omega

/-- For an arbitrary valid-size request and any possible continuation,
a stale echo cannot begin a successful suffix. The polled device already
holds a ready reply and spent one global and one local slot. Nothing here
permits returning the spent credits to the sender. -/
theorem wrong_echo (p : Packet) (e : UInt8) (rest : Bytes) (n : Nat)
    (room : 0 < w.slots.toNat) (credit : 0 < w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (bad : e ≠ (w.aSlots.toNat-1).toUInt8) :
    let a := ready w p
    (∃ msg, serial a false = some msg) ∧ a.words.slots.toNat + 1 = w.slots.toNat ∧
    a.words.aSlots.toNat + 1 = w.aSlots.toNat ∧ echo a false e = none ∧
    loop (n+1) w (framed p ++ e :: rest) = none := by
  obtain ⟨_,_,one,_⟩ := Sys.KServiceWindow.complete w [p] room credit small
  cases one with
  | @cons _ _ r t _ _ _ out ack _ =>
    obtain ⟨g,a⟩ := debit out ack room credit small
    rw [show w.aSlots.toNat-1 = t.aSlots.toNat by omega] at bad
    have ne : e ≠ t.aSlots.toUInt8 := bad
    have exactAck := ack
    rw [Sys.KServiceWindow.binding out,ite_eq_left rfl] at exactAck
    have state : (ready w p).words = t := congrArg Sys.KServiceMailbox.Device.words (Option.some.inj exactAck)
    dsimp only
    rw [state,Sys.KServiceWindow.binding out e,ite_eq_right ne,step (split_iff.mpr rfl) out ack,
      ite_eq_right ne]
    exact ⟨⟨_,out⟩,g,a,rfl,rfl⟩

theorem missing_echo (p : Packet) (w : Words) (n : Nat) : loop (n+1) w (framed p) = none := by
  have h : split (framed p) = none := by
    have r := Sys.KServiceFraming.roundtrip p.val [] p.property
    rw [List.append_nil] at r
    rw [split,framed,r]
  rw [loop,h]; rfl

theorem overflow (lo hi : UInt8) (rest : Bytes) (w : Words) (n : Nat)
    (over : 268 < Sys.KServiceFraming.size lo hi) : loop (n+1) w (lo :: hi :: rest) = none := by
  rw [loop,split,Sys.KServiceFraming.oversized lo hi rest over]; rfl

theorem truncated (lo hi : UInt8) (rest : Bytes) (w : Words) (n : Nat)
    (bound : Sys.KServiceFraming.size lo hi ≤ 268) (short : rest.length < Sys.KServiceFraming.size lo hi) :
    loop (n+1) w (lo :: hi :: rest) = none := by
  rw [loop,split,Sys.KServiceFraming.incomplete lo hi rest bound short]; rfl

#print axioms split_iff
#print axioms wrong_echo
#print axioms missing_echo
#print axioms overflow
#print axioms truncated
#print axioms sound
#print axioms complete
#print axioms volume_eq

end FormLang.Architecture.ServicePilotWireWindow
