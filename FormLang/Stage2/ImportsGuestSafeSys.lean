import FormLang.Stage2.ImportsGuestSafeSpan

/-! The Sys short-cut scans the bounded root text. Its nonzero arm either
iterates on the next character or switches to the DFS with tickets intact. -/
namespace FormLang.Stage2.ImportsGuest.Safety

structure Ready (xs : Tickets) (s : St) : Prop where
  db : Heap true (s.regs R.limit) (s.regs R.heap) s.mem xs
  root : Root s
  cap : weight xs ≤ 786432
  charge : s.regs R.heap + 5 * weight xs ≤ 15285760
  out : s.regs R.out = 1048576

variable {s : St} {xs : Tickets} {e : Nat}

private theorem copySys (hi : s.regs R.p < 4797152) (lo : s.regs R.start ≤ s.regs R.p)
    (room : s.regs R.out + (s.regs R.p - s.regs R.start) ≤ 1835009) : Guard B.copy_sys s := by
  induction fuel : s.regs R.p - s.regs R.start using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .store (by import_bounds) (.assign (by import_bounds) (.assign (by import_bounds) ?_))
    refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => .jump (success (show s.regs R.out + 1 ≤ 1835010 by omega)))
    intro hit
    have lt : s.regs R.start + 1 < s.regs R.p := of_decide_eq_true hit
    have step : s.regs R.out + 1 + (s.regs R.p - (s.regs R.start + 1)) ≤ 1835009 := by omega
    exact ih (s.regs R.p - (s.regs R.start+1)) (by omega) hi (Nat.le_of_lt lt) step rfl

private theorem sysEnd (a : Ready xs s) (hi : s.regs R.p < 4797152)
    (lo : s.regs R.start ≤ s.regs R.p) (room : s.regs R.p - s.regs R.start ≤ 786432)
    (go : Guard B.resolve s) : Guard B.sys_end s := by
  have out := a.out
  refine .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  intro _
  have cap : s.regs R.out + 1 + (s.regs R.p - s.regs R.start) ≤ 1835009 := by omega
  exact .store (by import_bounds) (.assign (by import_bounds) (.label (copySys hi lo cap)))

private theorem opcodes (go : Guard B.resolve s) (op : Guard B.opcode s) :
    Guard (B.sys.drop 6) s := by
  iterate 10 refine .branch ⟨trivial,trivial⟩ (fun _ => op) (fun _ => ?_)
  iterate 2 refine .branch ⟨trivial,trivial⟩ (fun _ => go) (fun _ => ?_)
  exact .label op

private theorem classifySys (go : Guard B.resolve s) (loop : Guard B.sys s)
    (op : Guard B.opcode s) : Guard (B.sys.drop 3) s := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => loop) ?_
  refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => go) ?_
  exact fun _ => .branch ⟨trivial,trivial⟩ (fun _ => loop) (fun _ => opcodes go op)

private theorem sysLoop (a : Ready xs s) (lo : s.regs R.start ≤ s.regs R.p)
    (hi : s.regs R.p ≤ e) (bound : e < 4797152) (room : e - s.regs R.start ≤ 786432)
    (zero : s.mem e = 0) (go : ∀ {t}, Ready xs t → Guard B.resolve t) : Guard B.sys s := by
  induction fuel : e - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    let t := setReg s R.ch (s.mem (s.regs R.p))
    have ta : Ready xs t := ⟨a.db,a.root,a.cap,a.charge,a.out⟩
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · exact fun _ => sysEnd ta (show s.regs R.p < 4797152 by omega) lo
        (show s.regs R.p - s.regs R.start ≤ 786432 by omega) (go ta)
    intro nz
    have live : s.mem (s.regs R.p) ≠ 0 := of_decide_eq_false nz
    have lt : s.regs R.p < e := Nat.lt_of_le_of_ne hi (fun eq => live (eq ▸ zero))
    let u := setReg t R.p (s.regs R.p + 1)
    have ua : Ready xs u := ⟨a.db,a.root,a.cap,a.charge,a.out⟩
    have next := @ih (e - (s.regs R.p + 1)) (by omega)
    refine .assign (by import_bounds) (classifySys (go ua) (@next u ua (Nat.le_succ_of_le lo) lt room zero rfl) ?_)
    exact .assign trivial (.jump (@next (setReg u R.kind 1) ⟨a.db,a.root,a.cap,a.charge,a.out⟩
      (Nat.le_succ_of_le lo) lt room zero rfl))

theorem sys (a : Ready xs s) (cursor : s.regs R.p = s.mem (s.regs R.root + 3))
    (start : s.regs R.start = s.regs R.p) (go : ∀ {t}, Ready xs t → Guard B.resolve t) :
    Guard B.sys s := by
  obtain ⟨ys,e,text,len,_⟩ := a.db.spend a.root.1 (.inl rfl) a.root.2
  have range := text.range
  have le := text.le
  have cap := a.cap
  exact sysLoop a (Nat.le_of_eq start) (by rw [cursor]; exact le) (by omega)
    (by rw [start,cursor]; omega) text.zero go

end FormLang.Stage2.ImportsGuest.Safety
