import FormLang.Architecture.ServiceResidentEchoOutcome
import FormLang.Architecture.ServiceResidentEchoField
import FormLang.Architecture.ServiceResidentEchoDrop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- A comparison does not change the session operands or retire the owner.
Only a complete match reaches the half-word AND. -/
private structure Held (v c : Core) : Prop where
  ready : Ready c
  owner : c.bp = v.bp
  mask : c.mask = v.mask
  want : ∀ w : Field, w.want c = w.want v

private theorem Held.next {v c w bs} (h : Held v c) (len : List.length bs ≤ Field.size w) (ok : Bool) :
    Held v (w.finish c bs ok) := by
  refine ⟨h.ready.finish len ok, ?_, ?_, fun g => (unchanged w c len ok g).trans (h.want g)⟩
  · cases ok <;> cases w <;> exact h.owner
  · cases ok <;> cases w <;> exact h.mask

private def front : List Field → Nat
  | [] => 0x11eaf0
  | w::_ => w.start

private def linked : List Field → Prop
  | [] => True
  | w::ws => w.next = front ws ∧ linked ws

private def setupAt (ws : List Field) (c : Core) := front ws = 0x11eaa6 → c.di = 0x11afd8

private theorem forward {ws v c w} (order : Field.next w = front ws) :
    setupAt ws (w.finish c (w.want v) true) := by
  intro here
  have test := order.trans here
  have isNonce : w = .nonce := by cases w <;> first | rfl | contradiction
  subst w
  change 0x11afd0+(Field.nonce.want v).length = 0x11afd8
  rw [Field.length]; rfl

private theorem trace {st d v ws i r j l pass n c}
    (p : Plan st d v ws i r j l pass n) (h : Held v c) (order : linked ws) (prep : setupAt ws c) :
    ∃ b m, At st d m c (front ws) i r b (if pass then 0x11eaf0 else 0x11e77c) j l ∧
      Held v b ∧ n = m + (if pass then 6 else 0) := by
  induction p generalizing c with
  | done i r => exact ⟨c,0,At.idle st d c 0x11eaf0 i r,h,rfl⟩
  | @stop w ws i r j ok bs n part stop =>
    have args : Args w c := by intro eq; subst w; exact prep rfl
    have run := field w h.ready args part
    have held := h.next (w:=w) (bs:=bs) (Part.size part).1 ok
    have exit : w.exitPC c bs ok = 0x11e77c := by rw [Field.exitPC,h.want,ite_eq_right stop]
    rw [exit] at run
    exact ⟨w.finish c bs ok,_,run,held,rfl⟩
  | @move w ws i r mid j l pass n k part _ ih =>
    obtain ⟨eq,order⟩ := (show w.next = front ws ∧ linked ws from order)
    have args : Args w c := by intro e; subst w; exact prep rfl
    have run := field w h.ready args part
    have exit : w.exitPC c (w.want v) true = front ws := by
      rw [Field.exitPC, h.want, ite_eq_left ⟨rfl,rfl⟩, eq]
    rw [exit, Field.length] at run
    have held := h.next (w:=w) (bs:=w.want v) (Nat.le_of_eq (w.length v)) true
    obtain ⟨b,m,tail,post,time⟩ := ih held order (forward eq)
    exact ⟨b,_,run.join tail,post,by rw [time,Nat.add_assoc]⟩

/-- Just before retirement, even a complete successful comparison has
not yet removed the owner. Refusals stop at this cut. -/
theorem Plan.checked {c st d i r j l pass n}
    (p : Plan st d c fields i r j l pass n) (h : Ready c) :
    ∃ b m, At st d m c 0x11ea31 i r b (if pass then 0x11eaf0 else 0x11e77c) j l ∧
      Ready b ∧ b.bp = c.bp ∧ b.mask = c.mask ∧ n = m + (if pass then 6 else 0) := by
  have init : Held c c := ⟨h,rfl,rfl,fun _ => rfl⟩
  obtain ⟨b,m,s,final,time⟩ := trace p init ⟨rfl,rfl,rfl,trivial⟩ (by intro e; contradiction)
  exact ⟨b,m,s,final.ready,final.owner,final.mask,time⟩

private theorem finish_trace {v st d i r out j l pass n b}
    (p : Plan st d (source v out) fields i r j l pass n) (h : Ready (source v out))
    (s : At st d n (source v out) 0x11ea31 i r b (target (source v out) pass) j l)
    (ready : Ready b) (owner : b.bp = v.r 5)
    (mask : b.mask = if pass then (cleared (source v out)).mask else v.r 13) :
    ∃ t, Outcome v st d i r out j l pass n t := by
  obtain ⟨a,f,q,z,path⟩ := s (v.r 0) (v.r 1) (v.r 2) v.zf
  exact ⟨_,p,path,rfl,rfl,rfl,ready.sp.trans h.sp.symm,owner,ready.port.trans h.port.symm,mask⟩

private theorem exit_eq {a c : Core} (eq : (cleared a).mask = (cleared c).mask) :
    destination (cleared a).mask = target c true := by
  rw [target, ite_eq_left rfl,eq]

private theorem succeed {v st d i r out j l b m}
    (p : Plan st d (source v out) fields i r j l true (m+6)) (h : Ready (source v out))
    (s : At st d m (source v out) 0x11ea31 i r b 0x11eaf0 j l)
    (ready : Ready b) (owner : b.bp = (source v out).bp) (mask : b.mask = (source v out).mask) :
    ∃ t, Outcome v st d i r out j l true (m+6) t := by
  have eq : (cleared b).mask = (cleared (source v out)).mask := by simp only [cleared,mask,owner]
  have done := drop_bit (st:=st) (d:=d) (i:=j) (r:=l) ready.text
  rw [exit_eq eq] at done
  have kept : Ready (cleared b) := ⟨ready.text,ready.sp,ready.bp,ready.port⟩
  apply finish_trace p h (s.join done) kept owner
  rw [ite_eq_left rfl,eq]

/-- Execute all and only the paid instructions, including calls, returns,
comparisons and the final mask decision. -/
theorem Plan.execute {v st d i r out j l pass n}
    (p : Plan st d (source v out) fields i r j l pass n) (h : Ready (source v out)) :
    ∃ t, Outcome v st d i r out j l pass n t := by
  obtain ⟨b,m,s,ready,owner,mask,rfl⟩ := p.checked h
  cases pass with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at p s ⊢
    rw [show (0x11e77c:Nat) = target (source v out) false from rfl] at s
    apply finish_trace p h s ready owner
    simp only [Bool.false_eq_true, ↓reduceIte]; exact mask
  | true =>
    simp only [↓reduceIte] at p s ⊢
    exact succeed p h s ready owner mask

#print axioms Plan.checked
#print axioms Plan.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
