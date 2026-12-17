import FormLang.Stage2.ModuleGuestRootRow
import FormLang.Stage2.ModuleGuestRootSys

/-! An ordinary program row either participates in Sys validation or is
skipped as part of a named program. Only the very first row can select the
named language. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t u : St} {line : Cells} {k sep : Nat}

/-- The complete memory and register frame needed until `program`. -/
structure Stable (s t : St) : Prop where
  root : t.regs R.root = s.regs R.root
  endPtr : t.regs R.end = s.regs R.end
  mode : t.regs R.mode = s.regs R.mode
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  heap : t.regs R.heap = s.regs R.heap
  frame : ∀ a, a ≠ 5001 → t.mem a = s.mem a

theorem Stable.refl : Stable s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.root.trans a.root,b.endPtr.trans a.endPtr,b.mode.trans a.mode,b.names.trans a.names,
    b.terms.trans a.terms,b.heap.trans a.heap,fun i h => (b.frame i h).trans (a.frame i h)⟩

theorem Row.stable (r : Row line s t) : Stable s t := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun a _ => congrFun r.mem a⟩
  all_goals exact r.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Row.linePtr (r : Row line s t) : t.regs R.line = s.regs R.line :=
  r.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Row.kind (r : Row line s t) : t.regs R.kind = s.regs R.kind :=
  r.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

def select (s : St) (line : Cells) :=
  if s.regs R.line = s.regs R.root ∧ token line = ascii "registers" then 2 else s.regs R.kind

structure BodyRoute (line : Cells) (k : Nat) (s t : St) : Prop where
  run : Run B.row s B.body t
  stable : Stable s t
  linePtr : t.regs R.line = s.regs R.line
  stop : t.regs R.stop = s.regs R.line + line.length
  kind : t.regs R.kind = k
  seen : t.mem 5001 ≠ 0 ↔ s.mem 5001 ≠ 0 ∨ k = 2

theorem routeBody (r : Row line s t) (ord : ordinary line = true) (mode : s.regs R.mode = 0)
    (seen : s.regs R.kind = 2 → s.mem 5001 ≠ 0) (lang : select s line = k) :
    ∃ u, BodyRoute line k s u := by
  have notDecl : token line ≠ ascii "def" ∧ token line ≠ ascii "theorem" := by
    simpa [ordinary,declaration] using ord
  have zero := r.stable.mode.trans mode
  have tests : Run B.dispatch t (B.dispatch.drop 5) t :=
    .no (decide_eq_false (not_not_intro r.start))
      (.no (decide_eq_false (mt r.defKey.mp notDecl.1))
        (.no (decide_eq_false (mt r.thmKey.mp notDecl.2))
          (.no (decide_eq_false (show t.regs R.mode ≠ 1 by omega))
            (.no (decide_eq_false (not_not_intro zero)) .refl))))
  have first : t.regs R.line = t.regs R.root ↔ s.regs R.line = s.regs R.root := by
    rw [r.linePtr,r.stable.root]
  unfold select at lang
  split at lang
  · rename_i hit
    let v := store (setReg t R.kind 2) 5001 1
    have path : Run (B.dispatch.drop 5) t B.body v :=
      .no (decide_eq_false (not_not_intro (first.mpr hit.1)))
        (.no (decide_eq_false (not_not_intro (r.named.mpr hit.2))) (.assign (.store (.label .refl))))
    exact ⟨v,r.run.trans (tests.trans path),r.stable.trans
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => ite_eq_right h⟩,r.linePtr,r.stop,lang,
      fun _ => .inr lang.symm,fun _ => Nat.one_ne_zero⟩
  · rename_i miss
    have path : Run (B.dispatch.drop 5) t B.body t := by
      by_cases h : t.regs R.line = t.regs R.root
      · have diff : t.regs R.key ≠ 8271880303297526131 := fun e => miss ⟨first.mp h,r.named.mp e⟩
        exact .no (decide_eq_false (not_not_intro h)) (.yes (decide_eq_true diff) .refl)
      · exact .yes (decide_eq_true h) .refl
    refine ⟨t,r.run.trans (tests.trans path),r.stable,r.linePtr,r.stop,r.kind.trans lang,?_⟩
    rw [r.mem]; exact ⟨.inl,fun h => h.elim id (fun e => seen (lang.trans e))⟩

structure BodyRow (line : Cells) (k : Nat) (s t : St) : Prop where
  run : Run B.row s B.next t
  stable : Stable s t
  stop : t.regs R.stop = s.regs R.line + line.length
  kind : t.regs R.kind = k
  seen : t.mem 5001 ≠ 0 ↔ s.mem 5001 ≠ 0 ∨ k = 2 ∨ line.any opcode = true

theorem bodyRow (ok : Clean line) (ord : ordinary line = true) (endCh : sep = 10 ∨ sep = 0)
    (live : line ≠ [] ∨ sep = 10) (data : At s.mem (s.regs R.line) (line ++ [sep]))
    (lo : 5001 < s.regs R.line) (mode : s.regs R.mode = 0)
    (seen : s.regs R.kind = 2 → s.mem 5001 ≠ 0) (lang : select s line = k)
    (valid : k ≠ 2 → SysChars line) : ∃ t, BodyRow line k s t := by
  obtain ⟨t,r⟩ := row ok endCh live data
  obtain ⟨u,body⟩ := routeBody r ord mode seen lang
  by_cases named : k = 2
  · exact ⟨u,body.run.trans (.yes (decide_eq_true (body.kind.trans named)) .refl),
      body.stable,body.stop,body.kind,fun _ => .inr (.inl named),fun _ => body.seen.mpr (.inr named)⟩
  · have bytes : At u.mem (u.regs R.line) line := by
      rw [body.linePtr]
      exact At_frame (At_append.mp data).1 fun a ha _ => body.stable.frame a (by omega)
    let v := setReg u R.p (u.regs R.line)
    obtain ⟨w,out⟩ := sys (s := v) (body.linePtr.symm ▸ lo : 5001 < u.regs R.line) bytes
      (by change u.regs R.line + line.length = u.regs R.stop; rw [body.linePtr,body.stop]) (valid named)
    have frame : Stable u w := by
      refine ⟨?_,?_,?_,?_,?_,?_,out.frame⟩
      all_goals exact out.regs _ (by decide) (by decide)
    refine ⟨w,body.run.trans (.no (decide_eq_false (mt (body.kind.symm.trans ·) named))
      (.assign (.label out.run))),body.stable.trans frame,
      (out.regs _ (by decide) (by decide)).trans body.stop,
      (out.regs _ (by decide) (by decide)).trans body.kind,?_⟩
    rw [out.seen,←or_assoc]; exact or_congr body.seen Iff.rfl

end FormLang.Stage2.ModuleGuest.Root
