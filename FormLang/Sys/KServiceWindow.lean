import FormLang.Sys.KServiceStream
import FormLang.Sys.KServiceMailboxBounds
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

/-- Once global credit is exhausted, neither channel can commit, even if
its own local credit remains positive. Existing ready replies are separate. -/
theorem stopped (d : Device) (zero : d.words.slots.toNat = 0) : service d = d := by
  have off : ∀ i, ¬ KServiceArbiter.Eligible (unpack d.words).state (mail (inbox d)) i :=
    fun _ h => h.2.1 zero
  have idle := (KServiceArbiter.idle _ _ (unpack d.words).turn).mpr ⟨off _,off _⟩
  have none : advance d.words (inbox d) = none := by
    apply (KServiceABI.idle _ _).mpr
    simp [KServiceArbiter.tick,idle]
  simp [service,none]

private theorem quiet (d : Device) (zero : d.words.slots.toNat = 0)
    (silent : ∀ i, KServiceMailbox.read d i = none) (es : List Event) :
    (es.foldl act d).words = d.words ∧ ∀ i, KServiceMailbox.read (es.foldl act d) i = none := by
  induction es generalizing d with
  | nil => exact ⟨rfl,silent⟩
  | cons e es ih =>
    have step : (act d e).words = d.words ∧ ∀ i, KServiceMailbox.read (act d e) i = none := by
      cases e with
      | poll => simpa only [act,stopped d zero] using And.intro (Eq.refl d.words) silent
      | release j n => simp [act,ack,silent]
      | offer j x =>
        cases h : slot d j with
        | pending | ready => simp [act,submit,h,silent]
        | empty =>
          simp only [act,submit,h,Option.getD_some]
          refine ⟨by cases j <;> rfl,fun i => ?_⟩
          by_cases same : j = i
          · subst i; simp [KServiceMailbox.read]
          · specialize silent i
            unfold KServiceMailbox.read at silent ⊢
            rw [KServiceMailbox.peer _ _ _ _ (Ne.symm same)]
            cases s : slot d i <;> simp [s] at silent ⊢
    obtain ⟨eq,none⟩ := ih (act d e) (by rw [step.1]; exact zero) step.2
    exact ⟨eq.trans step.1,none⟩

/-- Offers can still fill pending slots. No arbitrary suffix of polls,
offers or releases can change words or produce any more replies. -/
theorem cutoff (w : Words) (zero : w.slots.toNat = 0) (es : List Event) :
    let d : Device := ⟨w,.empty,.empty⟩
    let t := es.foldl act d
    committed d es = [] ∧ t.words = w ∧ service t = t ∧
      ∀ i, serial t i = none ∧ ∀ b, echo t i b = none := by
  intro d t
  have count := (committed_counts d es).1
  change t.words.slots.toNat + (committedFrames d es).length = w.slots.toNat at count
  have empty : (committedFrames d es).length = 0 := by omega
  simp only [committedFrames,List.length_map,List.length_eq_zero_iff] at empty
  obtain ⟨eq,silent⟩ := quiet d zero (by intro i; cases i <;> rfl) es
  refine ⟨empty,eq,stopped t (by omega),fun i => ?_⟩
  specialize silent i
  change KServiceMailbox.read t i = none at silent
  simp [serial,echo,ack,silent]

theorem Window.exhausted {w ps rs u} (win : Window w ps rs u)
    (room : w.slots.toNat = ps.length) (credit : ps.length ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) (es : List Event) :
    let d : Device := ⟨u,.empty,.empty⟩
    committed d es = [] ∧ (es.foldl act d).words = u ∧
      ∀ i, serial (es.foldl act d) i = none := by
  obtain ⟨_,_,other,_,g,_⟩ := complete w ps (Nat.le_of_eq room.symm) credit small
  obtain ⟨rfl,rfl⟩ := win.unique other
  obtain ⟨empty,eq,_,silent⟩ := cutoff u (by omega) es
  exact ⟨empty,eq,fun i => (silent i).1⟩

/-- Restart limitation: reinitializing the credits makes the first ticket
reusable, even if both the account contents and packet change. -/
theorem fresh_ticket (w : Words) (p : Packet) (room : w.slots.toNat = 6)
    (credit : w.aSlots.toNat = 6) :
    ∃ r t, serial (ready w p) false = some (reply r 5) ∧
      echo (ready w p) false 5 = some ⟨t,.empty,.empty⟩ := by
  obtain ⟨_,_,r,t,commit,readback,_,_,_,cost,_,release,_,_⟩ :=
    KServiceStream.delivery w p.val [] p.property (by omega) (by omega)
  change ready w p = _ at commit
  change KServiceMailbox.read (ready w p) false = _ at readback
  have fit : (ticket (ready w p) false).toNat ≤ 255 := by
    rw [commit]; change t.aSlots.toNat ≤ 255; omega
  obtain ⟨out,wide⟩ := exact_reply fit readback
  have five : t.aSlots.toUInt8 = 5 := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8,Nat.mod_eq_of_lt (by omega)]
    change _ = 5
    omega
  refine ⟨r,t,?_,?_⟩
  · rw [← five]; exact out
  · unfold echo; rw [← five,wide]; exact release

end FormLang.Sys.KServiceWindow
