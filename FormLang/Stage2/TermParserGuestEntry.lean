import FormLang.Stage2.TermParserGuestContracts

/-!
# Input and the two initialization prefixes of slot 10

The external data are the selector and the actual text, terminator and
counted spans. There is no condition on old register or scratch contents.
The text ceiling is chosen at entry and the action ceiling is chosen only
after the input has stopped being live.
-/
namespace FormLang.Stage2.TermParserGuest
open TermSource hiding Run
open SelfHost SelfHost.Stage1
open TermQuote (Snapshot)
open TermKernel (Mode)

def spans (snap : Snapshot) := ProofDriver.counted snap.image ++
  (ProofDriver.counted snap.source ++ ProofDriver.counted snap.payload)

def packet (text : Bytes) (snap : Snapshot) := (text ++ [0]) ++ spans snap

structure Input (mem : Mem) (m : Mode) (snap : Snapshot) (text : Bytes) : Prop where
  profile : mem 524284 = 524288 ↔ m = .hosted
  span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text
  fits : ∀ w ∈ snap.image, w < 2^64
  data : At mem 524288 (packet text snap)
  room : 524288 + (packet text snap).length ≤ 2300000

structure Started (s : St) (m : Mode) (snap : Snapshot) (text : Bytes) : Prop where
  input : Input s.mem m snap text
  pc : s.regs R.pc = 524288
  tok : s.regs R.tok = 2300000
  heap : s.regs R.heap = 4700004
  root : s.mem 4700000 = 0
  flags : s.mem 4999 = 0 ∧ s.mem 4998 = 0 ∧ s.mem 4997 = 0
  spaced : s.regs R.spaced = 0
  globals : s.regs R.globals = 0
  status : s.mem 524286 ≠ 0
  budget : s.regs R.budget = textLimit m

/-- Any quote sets the image flag. Payload sets its own flag but need not
set the source flag, even though its snapshot must traverse that span. -/
def Requested (mem : Mem) (i : Nat) : Prop := i < 3 ∧ mem 4999 ≠ 0 ∧ mem (4999-i) ≠ 0

structure SnapshotStart (s : St) (snap : Snapshot) : Prop where
  status : s.mem 524286 ≠ 0
  lo : 524288 ≤ s.regs R.pc
  room : s.regs R.pc + 1 + (spans snap).length ≤ 2300000
  data : At s.mem (s.regs R.pc + 1) (spans snap)
  fits : ∀ w ∈ snap.image, w < 2^64

structure Saved (s t : St) (snap : Snapshot) : Prop where
  globals : t.regs R.globals = s.regs R.globals
  budget : t.regs R.budget = s.regs R.budget
  frame : ∀ k, 5000 ≤ k → k < 8000000 → t.mem k = s.mem k
  copied : ∀ i, Requested s.mem i → Copied t.mem snap i

structure Scanned (s : St) (m : Mode) (snap : Snapshot) (text : Bytes) : Prop where
  span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text
  start : SnapshotStart s snap
  globals : s.regs R.globals = 0
  budget : s.regs R.budget = textLimit m
  tokens : ∃ (a : Table) (ws : Bytes),
    Lexed a (Requested s.mem) (text.splitOn 10) ws ∧ At s.mem 2300000 ws ∧
    2300000 + ws.length ≤ 4700000 ∧ ∀ {n}, a.valid n → s.mem (a.addr n+3) = 0

variable {s t u : St} {m : Mode} {snap : Snapshot} {text : Bytes}

private def init (s : St) :=
  let s := setReg (setReg (setReg s R.pc 524288) R.tok 2300000) R.heap 4700004
  let s := store (store (store (store s 4700000 0) 4999 0) 4998 0) 4997 0
  let s := setReg (setReg s R.spaced 0) R.globals 0
  setReg (store s 524286 1) R.budget 131072

private theorem initialized (h : Input s.mem m snap text) : Input (init s).mem m snap text := by
  refine ⟨h.profile,h.span,h.fits,?_,h.room⟩
  exact At_upd_out (At_upd_out (At_upd_out (At_upd_out (At_upd_out h.data
    (.inr (Nat.le_trans h.room (by decide)))) (.inl (by decide))) (.inl (by decide)))
    (.inl (by decide))) (.inl (by decide))

theorem entry (h : Input s.mem m snap text) :
    ∃ t, Run B.entry s B.lex t ∧ Started t m snap text := by
  cases m with
  | small =>
    have sel : s.mem 524284 ≠ 524288 := fun e => by cases h.profile.mp e
    exact ⟨init s, .assign (.assign (.assign (.store (.store (.store (.store (.assign
      (.assign (.store (.assign (.yes (decide_eq_true sel) .refl))))))))))),
      initialized h,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,by exact Nat.one_ne_zero,rfl⟩
  | hosted =>
    have sel : ¬ s.mem 524284 ≠ 524288 := fun ne => ne (h.profile.mpr rfl)
    exact ⟨setReg (init s) R.budget 786432, .assign (.assign (.assign (.store (.store
      (.store (.store (.assign (.assign (.store (.assign (.no (decide_eq_false sel)
        (.assign (.label .refl))))))))))))),
      initialized h,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,by exact Nat.one_ne_zero,rfl⟩

private def beginState (s : St) :=
  let s := setReg (setReg (setReg s R.tok 2300000) R.stack 10000) R.scope 20000
  setReg (setReg (setReg s R.out 1048577) R.n 0) R.peak 0

private theorem limits (budget : s.regs R.budget = textLimit m) :
    ∃ t, Run B.begin_parse s B.action_limit t ∧ t.regs R.budget = m.limit ∧
      t.mem = s.mem ∧ t.regs R.globals = s.regs R.globals := by
  cases m with
  | small => exact ⟨s,.yes (decide_eq_true budget) .refl,budget,rfl,rfl⟩
  | hosted =>
    have large : s.regs R.budget ≠ 131072 := by rw [budget]; decide
    exact ⟨setReg s R.budget 524288,.no (decide_eq_false large) (.assign (.label .refl)),rfl,rfl,rfl⟩

theorem begin_parse (scan : Scanned s m snap text) (saved : Saved s t snap) :
    ∃ v, Run B.begin_parse t B.declaration v ∧ GrammarStart v m snap text := by
  obtain ⟨v,run,budget,mem,globals⟩ := limits (saved.budget.trans scan.budget)
  have status : v.mem 524286 ≠ 0 := by
    rw [mem,saved.frame _ (by decide) (by decide)]; exact scan.start.status
  refine ⟨beginState v,run.trans (.assign (.assign (.assign (.assign (.assign (.assign (.label .refl))))))),
    scan.span,status,budget,globals.trans (saved.globals.trans scan.globals),rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  obtain ⟨a,ws,lexed,here,room,zero⟩ := scan.tokens
  refine ⟨a,Requested s.mem,ws,lexed,?_,room,?_,?_⟩
  · apply At_frame here
    intro k lo hi
    exact (congrFun mem k).trans (saved.frame k (by omega) (by omega))
  · intro n valid
    obtain ⟨lo,hi⟩ := a.bounds valid
    exact (congrFun mem _).trans ((saved.frame _ (by omega) hi).trans (zero valid))
  · intro i used
    exact (saved.copied i used).frame fun k _ => congrFun mem k

end FormLang.Stage2.TermParserGuest
