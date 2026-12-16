import FormLang.Stage2.LogicFormulaGuestStack
import FormLang.Stage2.LogicLedgerGuest

/-!
# The non-recursive entries at `formula`

A spelling is read from the dictionary before the interner can clobber
`name`. Predicate syntax additionally checks the full binder pointer. The
word `Holds` without an opening bracket is an ordinary atom.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope Term Bytes Token ascii Keyword ident keywordKey_iff)

/-- Prefix ending just before the suffix test, with an actual interned node. -/
def Primary (addr : Names) (d : Pass) (n : Nat) (sc : Scope) (xs : List Raw) (s : St) (f : Table) :=
  ∃ t g x ys, Run B.formula s B.suffix t ∧ Parsed addr d (n+1) sc .primary xs x ys s t f g

variable {addr : Names} {d : Pass} {sc : Scope} {xs : List Raw} {s t : St}
  {f g : Table} {n : Nat} {w i : Bytes}

theorem Input.keyword (m : Input addr d sc (.good (.name w) :: xs) s f)
    (C : Context addr) {k v} (kw : Keyword k v) : Tactics.key s = v ↔ w = k := by
  have live := m.tape.live
  unfold Tactics.key
  rw [show word s = addr w from m.tape.head,m.ready.key live,keywordKey_iff (C.dict.id live) kw]

private theorem predicate (C : Context addr) (live : addr w ≠ 0)
    (ordinary : w ≠ ascii "forall") (other : w ≠ ascii "Holds")
    (run : Run B.formula s B.atom_done t) (stay : Stay s t f g)
    (same : t.mem 5004 = s.mem 5004) (atom : Hit g 0 (addr w) 0 (t.regs R.node))
    (m : Input addr d (.bound i) xs t g) (ok : ¬Rejected B.atom_done t)
    (br : word t = 91) (nz : t.regs R.binder ≠ 0) (eq : look t = t.regs R.binder)
    (close : t.mem (t.regs R.tok + 2) = 93) :
    Primary addr d n (.bound i) (.good (.name w) :: xs) s f := by
  obtain ⟨xs,rfl⟩ := m.tape.mark C.dict (t := .openList) rfl br
  have ptr := eq.trans m.binding.2
  obtain ⟨j,rest,rfl⟩ :=
    m.tape.tail.name (by change 3000000 ≤ look t; rw [ptr]; exact (C.dict.bounds m.binding.1).1)
  have matchName := (C.dict.inj m.tape.tail.live m.binding.1).mp (m.tape.tail.head.symm.trans ptr)
  subst j
  obtain ⟨ys,rfl⟩ := m.tape.tail.tail.mark C.dict (t := .closeList) rfl close
  have pre := pred_run br nz eq close
  have req : Input addr d (.bound i) ys (predReq t) g :=
    m.regs rfl rfl rfl rfl rfl rfl rfl (m.binding.same rfl) m.tape.tail.tail.tail
  obtain ⟨u,h,path,ready,ret⟩ := C.call req.ready (r := 0) (atom.root req.ready.inv)
    (by change 4 ≤ 5; decide) (by change 0 < 1943216; decide) rfl (noReject ok pre)
  have keep : Stay t (predReq t) g g := .same rfl rfl rfl rfl rfl rfl
  have post := req.returned ready ret (req.binders.other ret (by change 4 ≤ 5; decide)
    (by change 4 ≠ 3; decide))
  refine ⟨u,h,.extra (ident w),ys,run.trans (pre.trans path),
    (stay.trans keep).trans (.returned req.ready ret),post,
    Guard.empty ((returned_saved ret 5004 (by decide) (by decide)).trans same),
    .pred live (atom.grow ret.extendsTable) (returned_hit ret),?_⟩
  intro rest good
  exact ⟨.name w :: .openList :: .name i :: .closeList :: rest,by rw [good]; rfl,
    .pred ordinary other⟩

theorem atom_primary (C : Context addr) (m : Input addr d sc (.good (.name w) :: xs) s f)
    (l : Level (n+1) s) (ok : ¬Rejected B.formula s) (ordinary : Tactics.key s ≠ 3534730327660)
    (other : Tactics.key s ≠ 19561919091 ∨ look s ≠ 91) :
    Primary addr d n sc (.good (.name w) :: xs) s f := by
  have live := m.tape.live
  have nf := mt (m.keyword C .all).mpr ordinary
  have pre := atom_run l.room (m.tape.bound C.dict) ordinary other
  have req : Input addr d sc xs (atomReq (named s)) f :=
    m.regs rfl rfl rfl rfl rfl rfl rfl (m.binding.same rfl) m.tape.tail
  have name : (atomReq (named s)).regs R.a = addr w := m.tape.head
  obtain ⟨t,g,path,ready,ret⟩ := C.call req.ready (r := 1) (by rw [name]; exact .name live)
    (by change 0 ≤ 5; decide) (by change 0 < 1943216; decide) rfl (noReject ok pre)
  have run : Run B.formula s B.atom_done t := pre.trans path
  have keep : Stay s (atomReq (named s)) f f := .same rfl rfl rfl rfl rfl rfl
  have stay := keep.trans (.returned req.ready ret)
  have post := req.returned ready ret (req.binders.other ret (by change 0 ≤ 5; decide)
    (by change 0 ≠ 3; decide))
  have atom : Hit g 0 (addr w) 0 (t.regs R.node) := name ▸ returned_hit ret
  have same : t.mem 5004 = s.mem 5004 := returned_saved ret _ (by decide) (by decide)
  by_cases br : word t = 91
  · have after := noReject ok run
    obtain ⟨nz,eq,close⟩ := pred_guards post.pending after br
    have bracket : look s = 91 := (returned_word ret req).symm.trans br
    have nh := mt (m.keyword C .holds).mpr (other.resolve_right (fun ne => ne bracket))
    cases sc with
    | outer => exact False.elim (nz post.binding)
    | bound i => exact predicate C live nf nh run stay same atom post after br nz eq close
  · refine ⟨t,g,.name (ident w),xs,run.trans (plain_run br),stay,post,?_,.name live atom,?_⟩
    · cases sc <;> exact Guard.empty same
    intro rest good
    exact ⟨.name w :: rest,by rw [good]; rfl,.atom nf (not_head post.tape good br)⟩

theorem ledger_primary (C : Context addr) (m : Input addr d sc (.good (.name w) :: xs) s f)
    (l : Level (n+1) s) (ok : ¬Rejected B.formula s) (holds : Tactics.key s = 19561919091)
    (br : look s = 91) : Primary addr d n sc (.good (.name w) :: xs) s f := by
  have kw := (m.keyword C .holds).mp holds
  subst w
  obtain ⟨xs,rfl⟩ := m.tape.tail.mark C.dict (t := .openList) rfl br
  have pre := holds_run l.room (m.tape.bound C.dict) holds br
  have req : Input addr d sc (.good .openList :: xs) (named s) f :=
    m.regs rfl rfl rfl rfl rfl rfl rfl (m.binding.same rfl) m.tape.tail
  obtain ⟨t,g,ws,ys,path,ready,tape,r⟩ := ledger C req.ready req.directive req.tape (noReject ok pre)
  have keep : Stay s (named s) f f := .same rfl rfl rfl rfl rfl rfl
  have stay := keep.trans (Stay.mk r.toFrame r.stack r.binder fun i lo _ hi => r.saved i lo hi)
  have post : Input addr d sc ys t g := ⟨ready,m.binders.stable stay.grow r.binders,
    stay.toFrame.directive m.directive,stay.mode.trans m.mode,stay.variableId.trans m.variableId,
    m.binding.same stay.binder,tape⟩
  have val := r.value
  rw [req.mode,req.variableId] at val
  refine ⟨t,g,.ledger (ws.map ident),ys,pre.trans path,stay,post,?_,.ledger r.live val,?_⟩
  · rw [show ledgers sc (.ledger (ws.map ident)) = [ws.map ident] by cases sc <;> rfl]
    intro v pick
    simpa [named,scan,shift,setReg] using r.guard v pick
  · intro rest good
    obtain ⟨ts,eq,h⟩ := r.parse rest good
    exact ⟨.name (ascii "Holds") :: .openList :: ts,by rw [eq]; rfl,.holds h⟩

end FormLang.Stage2.LogicParserGuest.Climb
