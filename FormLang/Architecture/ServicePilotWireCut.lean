import FormLang.Architecture.ServicePilotWireStop

/-! Wire bytes transferred through the first refused exchange. As in WireStop,
all replies through the cutoff are complete. A timeout contributes no byte.
The completed mailbox schedule on the paid packets is used only to identify
receipts. Its last release need not have occurred on the wire. -/
namespace FormLang.Architecture.ServicePilotWireCut
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceFraming (frame receive size)
open Sys.KServiceWindow (Packet Window ready reply transfers)
open Sys.KServiceAckWire (serial echo)
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotWireWindow (Block Bytes framed peer traffic volume)
open ServicePilotWireStop (Reason Cut Refused)
open ServicePilotMailWindow (events realizes)

def received (log : List Block) : Bytes := log.flatMap fun
  | .rx bs => bs
  | .tx _ => []

/-- Preserve reply boundaries, including the ticket byte of each reply. -/
def sent (log : List Block) : List Bytes := log.filterMap fun
  | .tx bs => some bs
  | .rx _ => none

/-- Each channel-zero receipt carries the post-debit credit as its ticket. -/
def replies (credit : Nat) (rs : List (Nat × Response)) : List Bytes :=
  match rs with
  | [] => []
  | (_,r) :: rest => reply r (credit-1).toUInt8 :: replies (credit-1) rest

def partialRx : Bytes → List Block
  | [] => []
  | bs => [.rx bs]

/-- Only the two terminal errors that consume a decisive byte allow an
arbitrary unread suffix. A failed echo is read *after* the paid reply. -/
inductive Last (t : Words) : Reason → List Block → Bytes → Prop where
  | short {bs} (cut : receive bs = none) : Last t .short (partialRx bs) []
  | oversized {lo hi rest} (over : 268 < size lo hi) :
      Last t .oversized [.rx [lo,hi]] rest
  | missing {p r ticket} (out : serial (ready t p) false = some (reply r ticket)) :
      Last t (.missing p) [.rx (framed p),.tx (reply r ticket)] []
  | wrong {p r ticket e rest} (out : serial (ready t p) false = some (reply r ticket))
      (bad : echo (ready t p) false e = none) :
      Last t (.wrong p e) [.rx (framed p),.tx (reply r ticket),.rx [e]] rest

structure Stopped (n : Nat) (w : Words) (bs : Bytes) (c : Cut) (log : List Block)
    (unread : Bytes) : Prop where
  before : c.released.length < n
  shape : ∃ rs t last, Window w c.released rs t ∧
    log = traffic w.aSlots.toNat c.released rs ++ last ∧ Last t c.reason last unread
  input : bs = received log ++ unread
  output : sent log = replies w.aSlots.toNat
    (committedReceipts ⟨w,.empty,.empty⟩ (events w c.paid))

variable {n : Nat} {w t u : Words} {bs rest unread : Bytes} {c : Cut} {log : List Block}
  {ps : List Packet} {rs : List (Nat × Response)} {p : Packet} {why : Reason}

private theorem packet_eq (ok : receive bs = some (.packet p.val p.property,rest)) :
    bs = framed p ++ rest := by
  obtain ⟨body,fit⟩ := p
  match bs with
  | [] | [_] => contradiction
  | lo :: hi :: more =>
    simp only [receive] at ok
    split at ok
    · split at ok
      · rename_i full
        simp only [Option.some.injEq,Prod.mk.injEq,Sys.KServiceABI.Input.packet.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp only [framed,frame,List.cons_append,full,List.take_append_drop,List.cons.injEq,and_true]
        simp only [← UInt8.toNat_inj,UInt8.toNat_ofNat',size]
        have := lo.toNat_lt
        have := hi.toNat_lt
        omega
      · contradiction
    · cases ok

private theorem header_eq (ok : receive bs = some (.overflow,rest)) :
    ∃ lo hi, bs = lo :: hi :: rest ∧ 268 < size lo hi := by
  match bs with
  | [] | [_] => contradiction
  | lo :: hi :: more =>
    simp only [receive] at ok
    split at ok
    · split at ok <;> cases ok
    · rename_i over
      cases ok
      exact ⟨lo,hi,rfl,Nat.lt_of_not_ge over⟩

private theorem one (p : Packet) (room : 0 < t.slots.toNat) (credit : 0 < t.aSlots.toNat)
    (small : t.aSlots.toNat ≤ 256) :
    ∃ r u, Window t [p] [(0,r)] u ∧
      serial (ready t p) false = some (reply r (t.aSlots.toNat-1).toUInt8) := by
  obtain ⟨_,u,win,_,_,a,_⟩ := Sys.KServiceWindow.complete t [p] room credit small
  have eq : t.aSlots.toNat - 1 = u.aSlots.toNat := Nat.sub_eq_of_eq_add a.symm
  rw [eq]
  cases win with
  | cons out ack tail => cases tail; exact ⟨_,_,.cons out ack (.nil _),out⟩

private theorem last_exists (h : why.atEnd t bs) (room : 0 < t.slots.toNat)
    (credit : 0 < t.aSlots.toNat) (small : t.aSlots.toNat ≤ 256) :
    ∃ last unread vs u, Last t why last unread ∧ bs = received last ++ unread ∧
      Window t why.extra vs u ∧ sent last = replies t.aSlots.toNat vs := by
  cases why with
  | short =>
    refine ⟨_,[],[],t,.short h,?_,.nil _,?_⟩ <;> cases bs <;> simp [partialRx,received,sent,replies]
  | oversized =>
    obtain ⟨rest,parse⟩ := h
    obtain ⟨lo,hi,rfl,over⟩ := header_eq parse
    exact ⟨_,rest,[],t,.oversized over,rfl,.nil _,rfl⟩
  | missing p =>
    obtain ⟨r,u,win,out⟩ := one p room credit small
    refine ⟨_,[],_,u,.missing out,?_,win,rfl⟩
    simpa [received] using packet_eq (p := p) h
  | wrong p e =>
    obtain ⟨⟨rest,parse⟩,bad⟩ := h
    obtain ⟨r,u,win,out⟩ := one p room credit small
    refine ⟨_,rest,_,u,.wrong out bad,?_,win,rfl⟩
    simpa [received] using packet_eq (p := p) parse

/-- Concatenation threads the actual retained words into the next window. -/
theorem extend {qs vs} (win : Window w ps rs t) (tail : Window t qs vs u) :
    Window w (ps ++ qs) (rs ++ vs) u := by
  induction win with
  | nil => exact tail
  | cons out ack _ ih => exact .cons out ack (ih tail)

/-- The received bytes of any acknowledged prefix, and the reply boundary
for any continuation at the remaining credit. -/
theorem released (win : Window w ps rs t) (a : Nat) (vs : List (Nat × Response)) :
    received (traffic a ps rs) = peer a ps ∧
    replies a (rs ++ vs) = sent (traffic a ps rs) ++ replies (a-ps.length) vs := by
  induction win generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ ih =>
    obtain ⟨src,out⟩ := ih (a-1)
    rw [traffic,peer,List.cons_append,replies,List.length_cons,Nat.add_comm _ 1,← Nat.sub_sub]
    exact ⟨congrArg (fun xs => _ ++ _ :: xs) src,congrArg (_ :: ·) out⟩

/-- Use the released prefix from `Refused` and complete at most one more
mailbox step to identify the bytes sent before the failed echo. -/
theorem exists_stopped (h : Refused n w bs c) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    ∃ log unread, Stopped n w bs c log unread := by
  obtain ⟨before,rs,t,tail,win,src,fail⟩ := h
  obtain ⟨_,_,front,_,g,a,_⟩ := Sys.KServiceWindow.complete w c.released
    (by omega) (by omega) small
  obtain ⟨rfl,rfl⟩ := win.unique front
  obtain ⟨last,unread,vs,u,ending,readLast,paidLast,sentLast⟩ :=
    last_exists fail (by omega) (by omega) (by omega)
  have paid : c.paid.length ≤ n := by
    rw [Cut.paid,List.length_append]
    cases c.reason <;> simp only [Reason.extra,List.length_cons,List.length_nil] <;> omega
  have receipts := (realizes (extend win paidLast) (Nat.le_trans paid room)
    (Nat.le_trans paid credit) small).2.2
  obtain ⟨readFront,sentFront⟩ := released win w.aSlots.toNat vs
  rw [Nat.sub_eq_of_eq_add a.symm] at sentFront
  refine ⟨_,unread,before,⟨rs,t,last,win,rfl,ending⟩,?_,?_⟩
  · rw [src,readLast,← readFront,← List.append_assoc]
    simp only [received,List.flatMap_append]
  · rw [Cut.paid,receipts,sentFront,← sentLast]
    simp only [sent,List.filterMap_append]

private theorem final_unique {other suffix} (left : Last t why log unread)
    (right : Last t why other suffix) (src : received log ++ unread = received other ++ suffix) :
    log = other ∧ unread = suffix := by
  cases left with
  | short =>
    cases right
    have read (xs : Bytes) : received (partialRx xs) = xs := by
      cases xs <;> simp [partialRx,received]
    simp only [read,List.append_nil] at src
    exact ⟨congrArg partialRx src,rfl⟩
  | oversized =>
    cases right
    simp only [received,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.cons.injEq] at src
    obtain ⟨rfl,rfl,rfl⟩ := src
    exact ⟨rfl,rfl⟩
  | missing out =>
    cases right with
    | missing emitted => rw [Option.some.inj (out.symm.trans emitted)]; exact ⟨rfl,rfl⟩
  | wrong out _ =>
    cases right with
    | wrong emitted _ =>
      rw [Option.some.inj (out.symm.trans emitted)] at src ⊢
      exact ⟨rfl,List.append_cancel_left src⟩

/-- Although any suffix may follow a bad header or echo, the original
input determines both the cut log and the exact suffix left unread. -/
theorem Stopped.unique {other suffix} (left : Stopped n w bs c log unread)
    (right : Stopped n w bs c other suffix) : log = other ∧ unread = suffix := by
  obtain ⟨_,_,_,front,eq,ending⟩ := left.shape
  obtain ⟨_,_,_,front',eq',ending'⟩ := right.shape
  obtain ⟨rfl,rfl⟩ := front.unique front'
  have src := left.input.symm.trans right.input
  rw [eq,eq'] at src ⊢
  simp only [received,List.flatMap_append,List.append_assoc] at src
  obtain ⟨rfl,rfl⟩ := final_unique ending ending' (List.append_cancel_left src)
  exact ⟨rfl,rfl⟩

theorem Stopped.no_unread (h : Stopped n w bs c log unread)
    (timeout : c.reason = .short ∨ ∃ p, c.reason = .missing p) : unread = [] := by
  obtain ⟨_,_,_,_,_,ending⟩ := h.shape
  generalize c.reason = r at ending timeout
  cases ending <;> first | rfl | simp at timeout

/-- Compute unread bytes from the peer input alone. A framing overflow
consumes the header, not its declared body. A wrong echo consumes exactly
one byte after the final complete frame. -/
def leftover (credit : Nat) (bs : Bytes) (c : Cut) : Bytes :=
  let tail := bs.drop (peer credit c.released).length
  match c.reason with
  | .short | .missing _ => []
  | .oversized => tail.drop 2
  | .wrong p _ => (tail.drop (framed p).length).drop 1

theorem Stopped.leftover_eq (h : Stopped n w bs c log unread) :
    leftover w.aSlots.toNat bs c = unread := by
  obtain ⟨rs,t,last,win,eq,ending⟩ := h.shape
  have front := (released win w.aSlots.toNat []).1
  rw [leftover,h.input,eq,show ∀ a b, received (a ++ b) = received a ++ received b from
    fun a b => by simp only [received,List.flatMap_append],front,List.append_assoc,List.drop_left]
  generalize c.reason = why at ending ⊢
  cases ending with
  | short | oversized | missing => rfl
  | @wrong p r ticket e =>
    change (((framed p ++ [e]) ++ unread).drop (framed p).length).drop 1 = unread
    rw [List.append_assoc,List.drop_left]; rfl

/-- A short request may lack just the final byte of a 270-byte frame. -/
private theorem short_bound (cut : receive bs = none) : bs.length ≤ 269 := by
  match bs with
  | [] | [_] => simp
  | lo :: hi :: more =>
    simp only [receive] at cut
    split at cut
    · split at cut
      · contradiction
      · rename_i short
        rw [List.length_take] at short
        simp only [List.length_cons]
        omega
    · contradiction

/-- Final exchange bytes only, not counting a failed receive. -/
def limit : Reason → Nat
  | .short => 269
  | .oversized => 2
  | .missing p => p.val.length + 5
  | .wrong p _ => p.val.length + 6

/-- An attempted read with no byte transferred is not a block of traffic. -/
def timeoutReads (why : Reason) : Nat :=
  match why with
  | .short | .missing _ => 1
  | _ => 0

private theorem final_cost (h : Last t why log unread) :
    volume log ≤ limit why ∧ (why ≠ .short → volume log = limit why) := by
  cases h with
  | @short bs cut =>
    have len : volume (partialRx bs) = bs.length := by
      cases bs <;> simp [partialRx,volume,Block.data]
    rw [len]
    exact ⟨short_bound cut,fun ne => False.elim (ne rfl)⟩
  | oversized | missing | wrong => exact ⟨Nat.le_refl _,fun _ => rfl⟩

private theorem final_budget (why : Reason) : limit why + timeoutReads why ≤ 274 := by
  cases why with
  | short | oversized => decide
  | missing p | wrong p _ =>
    have := p.property
    simp only [limit,timeoutReads]
    omega

theorem Stopped.sharp (h : Stopped n w bs c log unread) :
    volume log ≤ transfers c.released + limit c.reason ∧
    (c.reason ≠ .short → volume log = transfers c.released + limit c.reason) := by
  obtain ⟨rs,t,last,win,rfl,ending⟩ := h.shape
  have add (xs ys : List Block) : volume (xs ++ ys) = volume xs + volume ys := by
    rw [volume,List.map_append,List.sum_append]; rfl
  rw [add,ServicePilotWireWindow.volume_eq win]
  obtain ⟨le,eq⟩ := final_cost ending
  exact ⟨Nat.add_le_add_left le _,fun ne => congrArg (_ + ·) (eq ne)⟩

/-- The single extra receive attempted on timeout also fits the budget. -/
theorem Stopped.attempts (h : Stopped n w bs c log unread) :
    volume log + timeoutReads c.reason ≤ 274 * n := by
  have := h.before
  have := h.sharp.1
  have := Sys.KServiceWindow.cost c.released
  have := final_budget c.reason
  omega

theorem Stopped.bound (h : Stopped n w bs c log unread) : volume log ≤ 274 * n :=
  Nat.le_trans (Nat.le_add_right _ _) h.attempts

/-- Include the five-byte MAIL greeting, which is outside the cut log. -/
theorem Stopped.six (h : Stopped n w bs c log unread) (six : n ≤ 6) :
    5 + volume log ≤ 1649 := by
  have := h.bound
  omega

/-- Only a wrong echo after a full-size last packet can consume the entire
byte allowance, and every earlier packet must also have maximal size. -/
theorem Stopped.tight (h : Stopped n w bs c log unread) :
    volume log = 274 * n ↔ c.released.length + 1 = n ∧
      (∀ p ∈ c.released, p.val.length = 268) ∧
      ∃ p e, c.reason = .wrong p e ∧ p.val.length = 268 := by
  rw [← Sys.KServiceWindow.tight]
  obtain ⟨le,eq⟩ := h.sharp
  have := h.before
  have := Sys.KServiceWindow.cost c.released
  have := final_budget c.reason
  constructor
  · intro full
    have max : limit c.reason = 274 := by omega
    refine ⟨by omega,by omega,?_⟩
    cases reason : c.reason with
    | short | oversized => simp [reason,limit] at max
    | missing p => have := p.property; rw [reason,limit] at max; omega
    | wrong p e => exact ⟨p,e,rfl,by rw [reason,limit] at max; omega⟩
  · rintro ⟨_,_,p,e,reason,full⟩
    specialize eq (by simp [reason])
    rw [reason,limit,full] at eq
    omega

#print axioms exists_stopped
#print axioms Stopped.unique
#print axioms Stopped.no_unread
#print axioms Stopped.leftover_eq
#print axioms Stopped.sharp
#print axioms Stopped.attempts
#print axioms Stopped.bound
#print axioms Stopped.six
#print axioms Stopped.tight

end FormLang.Architecture.ServicePilotWireCut
