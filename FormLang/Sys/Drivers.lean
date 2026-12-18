import FormLang.Sys.Core
import FormLang.Sys.Mmio

/-!
# Timer and console drivers over MMIO

Both drivers are straight-line `Sys` code, so their device-visible write traces
are exact (`Mmio.compile_straight` guarantees the machine performs them in this
order, one for one).

* Console: `puts cs` transmits a compile-time string. `puts_trace`: its trace is
  exactly one UART write per character, in order, from every state.
  `puts_cost`, `puts_isa`: `2 + 2·|cs|` instructions, `|cs|` stores, nothing else,
  exact on the ISA from every state.
  `puts_claim`: ledgered, the UART emits exactly `cs`.
* Timer: `armTimer t` writes deadline `t` to the `mtimecmp` register.
  `armTimer_trace`: exactly one write. `timer`: the device model (state = the
  armed deadline; an interrupt is pending once `mtime ≥ deadline`).
  `armTimer_claim`: ledgered, after arming, the interrupt fires at time `now`
  iff `t ≤ now`.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Drivers
open Isa Sys Mmio

/-! ## Emission bookkeeping -/

/-- Code after appending `s` (the empty program is absorbed). -/
def cat (c s : Stmt) : Stmt := match c with | .asm [] => s | c => .seq c s

theorem emit_run (s : Stmt) (g : Gen) : (emit s).run g = ((), ⟨g.next, cat g.code s⟩) := rfl

theorem run_bind {α β : Type} (x : Sys α) (f : α → Sys β) (g : Gen) :
    (x >>= f).run g = (f (x.run g).1).run (x.run g).2 := rfl

theorem run_pure {α : Type} (a : α) (g : Gen) : (pure a : Sys α).run g = (a, g) := rfl

theorem basics_cat (c s : Stmt) : basics (cat c s) = basics c ++ basics s := by
  unfold cat; split <;> simp_all [basics]

theorem straight_cat (c s : Stmt) (hc : Straight c = true) (hs : Straight s = true) :
    Straight (cat c s) = true := by
  unfold cat; split <;> simp_all [Straight]

theorem scost_cat (c s : Stmt) : scost (cat c s) = scost c + scost s := by
  unfold cat; split <;> simp [scost, Cost.zero_add]

/-! ## Console -/

/-- For each character: `li v c; st a v`. Uses no fresh registers. -/
def putsTail (a v : Exp) : List Nat → Sys Unit
  | [] => pure ()
  | c :: cs => do setImm v c; store a v; putsTail a v cs

def putsBasics (a v : Nat) (cs : List Nat) : List Basic :=
  cs.flatMap fun c => [.li v c, .st a v]

theorem putsTail_basics (a v : Exp) : ∀ (cs : List Nat) (g : Gen),
    basics ((putsTail a v cs).run g).2.code = basics g.code ++ putsBasics a.reg v.reg cs
  | [], g => by show basics g.code = basics g.code ++ []; simp
  | c :: cs, g => by
    have h := putsTail_basics a v cs
    simp only [putsTail, setImm, store, run_bind, emit_run] at h ⊢
    rw [h, basics_cat, basics_cat]
    simp [putsBasics, basics]

/-- Transmit a compile-time string. -/
def puts (cs : List Nat) : Sys Unit := do
  let a ← imm UART.base
  let v ← imm 0
  putsTail a v cs

theorem puts_basics (cs : List Nat) :
    basics (gen (puts cs)) = [.li 16 UART.base, .li 17 0] ++ putsBasics 16 17 cs := by
  have h := putsTail_basics ⟨16⟩ ⟨17⟩ cs ⟨18, .seq (.basic (.li 16 UART.base)) (.basic (.li 17 0))⟩
  simp only [gen, puts, imm, fresh, run_bind, emit_run] at h ⊢
  exact h

theorem putsBasics_trace (cs : List Nat) : ∀ (st : MSt), st.regs 16 = UART.base →
    mmioTrace UART (putsBasics 16 17 cs) st = cs.map (UART.base, ·) := by
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro st h
    simp only [putsBasics, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [mmioTrace]
    rw [ih _ (by simp [execB, upd, h])]
    simp [execB, upd, h, Window.mem, UART]

/-- **Console trace, every state.** Exactly one UART write per character, in order. -/
theorem puts_trace (cs : List Nat) (st : MSt) :
    mmioTrace UART (basics (gen (puts cs))) st = cs.map (UART.base, ·) := by
  rw [puts_basics]
  simp only [List.cons_append, List.nil_append, mmioTrace]
  rw [putsBasics_trace _ _ (by simp [execB, upd])]

/-- Straight-line: `puts` is a sequence of basics. -/
theorem putsTail_straight (a v : Exp) : ∀ (cs : List Nat) (g : Gen), Straight g.code = true →
    Straight ((putsTail a v cs).run g).2.code = true
  | [], g, h => h
  | c :: cs, g, h => by
    simp only [putsTail, setImm, store, run_bind, emit_run]
    exact putsTail_straight a v cs _ (straight_cat _ _ (straight_cat _ _ h rfl) rfl)

/-- **Console cost.** -/
theorem putsTail_cost (a v : Exp) : ∀ (cs : List Nat) (g : Gen),
    scost ((putsTail a v cs).run g).2.code = scost g.code + nsm cs.length (mk 2 0 1 0 0)
  | [], g => by
    show scost g.code = _
    apply cost_ext <;> simp
  | c :: cs, g => by
    simp only [putsTail, setImm, store, run_bind, emit_run]
    rw [putsTail_cost a v cs, scost_cat, scost_cat]
    apply cost_ext <;> simp [scost, bcost, mk] <;> omega

theorem puts_cost (cs : List Nat) : costOf (puts cs) = mk (2 + 2 * cs.length) 0 cs.length 0 0 := by
  have h := putsTail_cost ⟨16⟩ ⟨17⟩ cs ⟨18, .seq (.basic (.li 16 UART.base)) (.basic (.li 17 0))⟩
  refine h.trans ?_
  apply cost_ext <;> simp [scost, bcost, mk] <;> omega

theorem puts_straight (cs : List Nat) : Straight (gen (puts cs)) = true := by
  simp only [gen, puts, imm, fresh, run_bind, emit_run]
  exact putsTail_straight _ _ cs _ rfl

/-- `puts` is straight-line, so it runs from every state at exactly `puts_cost`. -/
theorem puts_isa (cs : List Nat) (st : MSt) :
    Steps (compile (gen (puts cs))) 0 st (compile (gen (puts cs))).length
      (srun (gen (puts cs)) st) (mk (2 + 2 * cs.length) 0 cs.length 0 0) :=
  puts_cost cs ▸ sys_straight _ (puts_straight cs) st

/-- **Ledgered console claim.** -/
def puts_claim (hw : List (Nat × Nat) → List Nat) (cs : List Nat) (st : MSt) : Claim where
  ledger := [uartAssumption hw]
  concl := hw (mmioTrace UART (basics (gen (puts cs))) st) = cs
  proof := fun h => by
    have := h _ (List.mem_singleton.mpr rfl)
    simp only [uartAssumption] at this
    rw [this, puts_trace]
    simp only [Device.run, uart]
    suffices ∀ (acc : List Nat), List.foldl (fun out w => out ++ [w.2]) acc
        (cs.map (UART.base, ·)) = acc ++ cs by simpa using this []
    induction cs with
    | nil => simp
    | cons c cs ih => intro acc; simp [ih]

/-! ## Timer -/

/-- `mtimecmp`: one word. -/
def CMP : Window := ⟨0x2000, 1⟩

def armTimer (t : Nat) : Sys Unit := do
  let a ← imm CMP.base
  let v ← imm t
  store a v

theorem armTimer_cost (t : Nat) : costOf (armTimer t) = mk 3 0 1 0 0 := by simp_cost

theorem armTimer_trace (t : Nat) (st : MSt) :
    mmioTrace CMP (basics (gen (armTimer t))) st = [(CMP.base, t)] := by
  show mmioTrace CMP (basics (.seq (.seq (.basic (.li 16 CMP.base)) (.basic (.li 17 t)))
    (.basic (.st 16 17)))) st = _
  simp [basics, mmioTrace, execB, upd, Window.mem, CMP]

/-- Timer model: state is the armed deadline (none = disarmed); a write arms it. -/
def timer : Device := ⟨Option Nat, fun _ w => some w.2⟩

/-- Interrupt pending at time `now`. -/
def Device.pending (d : Option Nat) (now : Nat) : Bool := match d with
  | some t => decide (t ≤ now) | none => false

/-- Hardware assumption: the real timer's armed deadline after a trace is `timer`'s. -/
def timerAssumption (hw : List (Nat × Nat) → Option Nat) : Assumption :=
  ⟨"CLINT mtimecmp latches the last written deadline", ∀ tr, hw tr = timer.run none tr⟩

/-- **Ledgered timer claim.** After `armTimer t`, the interrupt is pending at `now`
iff `t ≤ now`. -/
def armTimer_claim (hw : List (Nat × Nat) → Option Nat) (t now : Nat) (st : MSt) : Claim where
  ledger := [timerAssumption hw]
  concl := Device.pending (hw (mmioTrace CMP (basics (gen (armTimer t))) st)) now = decide (t ≤ now)
  proof := fun h => by
    have := h _ (List.mem_singleton.mpr rfl)
    simp only [timerAssumption] at this
    rw [this, armTimer_trace]; rfl

end FormLang.Sys.Drivers
