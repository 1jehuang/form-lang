import FormLang.Stage2.LogicLedgerGuestBuild

/-!
# `Holds[...]` in the resolved logical parser (slot 12)

The only callee boundary is `Context.intern`, the raw radix call. The
opening bracket and the lexer tape are inputs. No successful parse or
verdict is assumed in `ledger_or_reject`.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open LogicSource (Bytes)
open Radix Tactics Climb.Ledger

variable {addr : Names} {s : St} {f : Table} {j stop : Nat} {xs : List Raw} {pick : Option Bytes}

private theorem scanned_ready (ready : Ready addr s f) : Ready addr (scanned s j) f := by
  refine ready.frame rfl rfl rfl rfl ?_
  intro i outside
  exact mark_other (opened s) i (by unfold Local at outside; omega)

private theorem scanned_frame : Frame s (staged (scanned s j)) f f := by
  have keep := mark_other (opened s)
  exact ⟨fun _ => rfl, rfl, rfl, rfl, keep _ (by decide), keep _ (by decide), keep _ (by decide),
    fun i lo _ => keep i (by omega), fun i lo _ => keep i (by omega)⟩

/-- Recover the exact clean path prefix independently of the unconsumed raw
suffix. The latter may still contain malformed tokens. -/
theorem ledger_prefix_or_reject (C : Context addr) (ready : Ready addr s f)
    (dir : Directive addr s pick)
    (tape : Tape s.mem addr (s.regs R.tok) stop (.good .openList :: xs)) :
    Rejected B.holds s ∨ ∃ t g ws ys, Run B.holds s B.suffix t ∧ Ready addr t g ∧
      Tape t.mem addr (t.regs R.tok) stop ys ∧ Consumed xs ys ws ∧
      LedgerReturn addr s t f g pick xs ys ws := by
  by_cases pass : Rejected B.holds s
  · exact .inl pass
  obtain ⟨j, ys, ws, path⟩ := readPath C.dict ready.inv.pending dir tape pass
  have pre := path.run.trans (prepare (s := scanned s j) path.tape.head)
  obtain ⟨t, g, run, value⟩ := build C (scanned_ready (j := j) ready) tape.tail.lo path.range
    (noReject pass pre)
  right
  refine ⟨t, g, ws, ys, pre.trans run.run, run.ready, ?_, path.consumed,
    scanned_frame.trans run.toFrame, run.stack, run.binder, ?_, path.parse, ?_, ?_, value, run.binders⟩
  · rw [run.tok]
    exact path.tape.tail.frame run.tokens
  · intro i lo hi
    exact (run.saved i (by omega) hi).trans (mark_other (opened s) i (by omega))
  · rcases path.range with ⟨rfl, _⟩ | span
    · simp
    · exact span.live
  · rintro x rfl
    rw [run.saved 5004 (by decide) (by decide)]
    exact path.guard x dir

/-- Total alternative for arbitrary valid raw tape after recognition of
`Holds[`. Rejection is a real path to `halt` with nonzero status and zero
published length. Otherwise the result of the actual interner is in `node`.
The alternatives need not be exclusive: a later command can reject. -/
theorem ledger_or_reject (C : Context addr) (ready : Ready addr s f) (dir : Directive addr s pick)
    (tape : Tape s.mem addr (s.regs R.tok) stop (.good .openList :: xs)) :
    Rejected B.holds s ∨ ∃ t g ws ys, Run B.holds s B.suffix t ∧ Ready addr t g ∧
      Tape t.mem addr (t.regs R.tok) stop ys ∧ LedgerReturn addr s t f g pick xs ys ws := by
  rcases ledger_prefix_or_reject C ready dir tape with bad | ⟨t, g, ws, ys, run, post, tail, _, ret⟩
  · exact .inl bad
  exact .inr ⟨t, g, ws, ys, run, post, tail, ret⟩

/-- The ledger cut used by the precedence climber. In addition to preserving
binder and stack, this packet proves that every tag-3 entry was unchanged. -/
theorem ledger (C : Context addr) : LedgerCut C := by
  intro s f pick stop xs ready dir tape pass
  exact (ledger_or_reject C ready dir tape).resolve_left pass

end FormLang.Stage2.LogicParserGuest.Climb
