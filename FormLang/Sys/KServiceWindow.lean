import FormLang.Sys.KServiceStream
import FormLang.Sys.KServiceAckWire

/-! Buffered stop-and-wait windows on one trusted channel. Each round starts
with both slots empty. Atomic mailbox transitions, no competing writer and
no reset. No claim about compiler ordering, physical delivery or elapsed time. -/
namespace FormLang.Sys.KServiceWindow
open KService KServiceABI KServiceSession KServiceMailbox KServiceFraming KServiceAckWire

abbrev Packet := {bs : List UInt8 // bs.length ≤ 268}

def request (p : Packet) : Frame := ⟨0,p.val⟩

def ready (w : Words) (p : Packet) : Device :=
  service ⟨w,.pending (.packet p.val p.property),.empty⟩

def reply (r : Response) (ticket : UInt8) : List UInt8 :=
  [(encode r).1,(encode r).2,ticket]

/-- A transcript of the actual mailbox operations, not an assumed session
run. A peer may only reach the tail after echoing the emitted ticket. -/
inductive Window : Words → List Packet → List (Nat × Response) → Words → Prop where
  | nil (w) : Window w [] [] w
  | cons {w p r t ps rs u} (out : serial (ready w p) false = some (reply r t.aSlots.toUInt8))
      (released : echo (ready w p) false t.aSlots.toUInt8 = some ⟨t,.empty,.empty⟩)
      (rest : Window t ps rs u) : Window w (p :: ps) ((0,r) :: rs) u

theorem binding {w p r ticket} (out : serial (ready w p) false = some (reply r ticket))
    (e : UInt8) : echo (ready w p) false e =
      if e = ticket then some (put (ready w p) false .empty) else none :=
  echo_exact out e

theorem Window.unique {w ps rs u vs v} (left : Window w ps rs u)
    (right : Window w ps vs v) : rs = vs ∧ u = v := by
  induction left generalizing vs v with
  | nil => cases right; exact ⟨rfl,rfl⟩
  | @cons w p r t ps rs u out released _ ih =>
    cases right with
    | @cons _ _ r' t' _ _ _ out' released' rest =>
      have eq := Option.some.inj (out.symm.trans out')
      simp only [reply,List.cons.injEq] at eq
      have enc : encode r = encode r' := Prod.ext eq.1 eq.2.1
      have same : r = r' := Option.some.inj ((canonical.mpr enc).symm.trans (canonical.mpr rfl))
      rw [eq.2.2.1] at released
      have words := congrArg Device.words (Option.some.inj (released.symm.trans released'))
      change t = t' at words
      subst t'; subst r'
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem complete (w : Words) (ps : List Packet) (room : ps.length ≤ w.slots.toNat)
    (credit : ps.length ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    ∃ rs u, Window w ps rs u ∧
      Run (unpack w).state.bank (ps.map request) rs (unpack u).state.bank ∧
      u.slots.toNat + ps.length = w.slots.toNat ∧
      u.aSlots.toNat + ps.length = w.aSlots.toNat ∧ u.bSlots = w.bSlots := by
  induction ps generalizing w with
  | nil => exact ⟨[],w,.nil w,.nil _,rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.length_cons] at room credit
    obtain ⟨_,_,r,t,commit,readback,step,_,globalCost,localCost,peer,release,_,_⟩ :=
      KServiceStream.delivery w p.val [] p.property (by omega) (by omega)
    change ready w p = _ at commit
    change KServiceMailbox.read (ready w p) false = _ at readback
    have fit : (ticket (ready w p) false).toNat ≤ 255 := by
      rw [commit]; change t.aSlots.toNat ≤ 255; omega
    obtain ⟨out,wide⟩ := exact_reply fit readback
    obtain ⟨rs,u,tail,hist,g,a,b⟩ := ih t (by omega) (by omega) (by omega)
    refine ⟨_,u,.cons (r := r) out ?_ tail,.cons step hist,?_,?_,b.trans peer⟩
    · unfold echo; rw [wide]; exact release
    · rw [List.length_cons]; omega
    · rw [List.length_cons]; omega

theorem Window.refines {w ps rs u} (win : Window w ps rs u)
    (room : ps.length ≤ w.slots.toNat) (credit : ps.length ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) :
    Run (unpack w).state.bank (ps.map request) rs (unpack u).state.bank := by
  obtain ⟨_,_,other,hist,_⟩ := complete w ps room credit small
  obtain ⟨rfl,rfl⟩ := win.unique other
  exact hist

/-- Bytes transferred after MAIL: length, payload, three reply bytes, echo. -/
def transfers : List Packet → Nat
  | [] => 0
  | p :: ps => (frame p.val p.property).length + 3 + 1 + transfers ps

theorem cost (ps : List Packet) : transfers ps ≤ 274 * ps.length := by
  induction ps with
  | nil => simp [transfers]
  | cons p ps ih =>
    have h := p.property
    simp only [transfers,KServiceFraming.frame,List.length_cons]; omega

/-- Interrupting at any acknowledged boundary leaves exactly the retained
words used for the remaining requests. No credit or bank reset. -/
theorem Window.cut {w ps rs u} (win : Window w ps rs u) (n : Nat) :
    ∃ t, Window w (ps.take n) (rs.take n) t ∧ Window t (ps.drop n) (rs.drop n) u := by
  induction win generalizing n with
  | nil => exact ⟨_,by simp; constructor,by simp; constructor⟩
  | cons out ack tail ih =>
    cases n with
    | zero => exact ⟨_,.nil _,.cons out ack tail⟩
    | succ n =>
      obtain ⟨t,front,back⟩ := ih n
      exact ⟨t,.cons out ack front,back⟩

theorem tight (ps : List Packet) : transfers ps = 274 * ps.length ↔
    ∀ p ∈ ps, p.val.length = 268 := by
  induction ps with
  | nil => simp [transfers]
  | cons p ps ih =>
    have h := p.property
    have c := cost ps
    simp only [transfers,KServiceFraming.frame,List.length_cons,List.forall_mem_cons,← ih]
    omega

theorem pilot (w : Words) (ps : List Packet) (six : ps.length = 6)
    (room : w.slots.toNat = 6) (credit : w.aSlots.toNat = 6) :
    ∃ rs u, Window w ps rs u ∧
      (unpack u).state.bank = KServiceLedger.bank (unpack w).state.bank
        ((ps.map request).filterMap Frame.decode) ∧
      u.slots.toNat = 0 ∧ u.aSlots.toNat = 0 ∧ 5 + transfers ps ≤ 1649 := by
  obtain ⟨rs,u,win,hist,g,a,_⟩ := complete w ps (by omega) (by omega) (by omega)
  have h := cost ps
  exact ⟨rs,u,win,hist.final_bank,by omega,by omega,by omega⟩

end FormLang.Sys.KServiceWindow
