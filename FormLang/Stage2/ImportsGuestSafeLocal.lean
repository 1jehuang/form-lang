import FormLang.Stage2.ImportsGuestSafeKeyword
import FormLang.Stage2.ImportsGuestSafeStack

/-! A local row consumes its trimmed length and at most one separator.
A delimiter in the source pays for that separator, except on a final
unterminated row, where the reservation in `due` is released instead. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {s t : St} {xs : Tickets} {k e p n fuel : Nat}

private theorem Stable.live (same : Stable s t) (a : Live xs k e p s) : Live xs k e p t := by
  obtain ⟨mem,heap,limit,_,_,sp,_⟩ := same
  unfold Live; rw [mem,heap,limit,sp]; exact a

private theorem Stable.room (same : Stable s t) (b : Room s n) : Room t n := by
  obtain ⟨_,heap,_,out,requests,_⟩ := same
  unfold Room; rw [heap,out,requests]; exact b

theorem blank (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (row : Row s t e) (go : Next (credit xs k e (s.regs R.p))) : Guard B.next_line t := by
  have dec : credit xs k e (t.regs R.p) < credit xs k e (s.regs R.p) := by
    have := row.moved; have := row.hi
    unfold credit due; rw [ite_eq_left (show s.regs R.p < e by omega)]; split <;> omega
  exact go (row.stable.live (a.suffix row.lo row.hi)) ((row.stable.room b).cut (Nat.le_of_lt dec)) dec

private theorem emit (a : Live xs k e p s) (b : Room s n) (v : Nat) :
    Active xs k e p (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) (Isa.upd s.mem (s.regs R.out) v) := by
  have := a.top; have := b.low; have := b.high
  exact a.write (.inr ⟨by omega,by omega⟩) (by omega)

private theorem copyLine (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (lt : s.regs R.start < s.regs R.stop) (hi : s.regs R.stop < 4797152)
    (space : s.regs R.out + (s.regs R.stop - s.regs R.start) + credit xs k e (s.regs R.p) ≤ 1835009)
    (dec : credit xs k e (s.regs R.p) < fuel) (go : Next fuel) : Guard B.copy_line s := by
  induction left : s.regs R.stop - s.regs R.start using Nat.strongRecOn generalizing s with
  | ind left ih =>
    have next := emit a b (s.mem (s.regs R.start))
    have room : Budget (s.regs R.heap) (s.regs R.out+1) (s.regs R.requests) (credit xs k e (s.regs R.p)) :=
      ⟨Nat.le_succ_of_le b.low,by omega,b.base,b.bound,b.cap⟩
    refine .store (by import_bounds) (.assign (by import_bounds) (.assign (by import_bounds)
      (.branch ⟨trivial,trivial⟩ ?_ (fun _ => .jump (go next room dec)))))
    intro more
    have lt' : s.regs R.start + 1 < s.regs R.stop := of_decide_eq_true more
    have paid : s.regs R.out + 1 + (s.regs R.stop - (s.regs R.start+1)) +
        credit xs k e (s.regs R.p) ≤ 1835009 := by omega
    exact ih (s.regs R.stop - (s.regs R.start+1)) (by omega) next room lt' hi paid dec rfl

private theorem separator (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (lt : s.regs R.start < s.regs R.stop) (hi : s.regs R.stop < 4797152)
    (space : s.regs R.out + 1 + (s.regs R.stop - s.regs R.start) + credit xs k e (s.regs R.p) ≤ 1835009)
    (dec : credit xs k e (s.regs R.p) < fuel) (go : Next fuel) : Guard B.separator s := by
  have room : Budget (s.regs R.heap) (s.regs R.out+1) (s.regs R.requests) (credit xs k e (s.regs R.p)) :=
    ⟨Nat.le_succ_of_le b.low,by omega,b.base,b.bound,b.cap⟩
  exact .assign (by import_bounds) (.label (.assign trivial (.label (copyLine a room lt hi space dec go))))

private theorem localLine (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (lt : s.regs R.start < s.regs R.stop) (hi : s.regs R.stop < 4797152) (line : s.regs R.line < 4797152)
    (space : s.regs R.out + 1 + (s.regs R.stop - s.regs R.start) + credit xs k e (s.regs R.p) ≤ 1835009)
    (dec : credit xs k e (s.regs R.p) < fuel) (go : Next fuel) : Guard B.localLine s := by
  have newline : Guard B.newline s :=
    .store (by import_bounds) (.jump (separator (emit a b 10) b lt hi space dec go))
  have boundary : Guard B.boundary s :=
    .store (by import_bounds) (.label (separator (emit a b 0) b lt hi space dec go))
  have join : Guard B.join s :=
    .assign trivial (.store (by import_bounds) (.jump (separator (emit a b 32) b lt hi space dec go)))
  have first : Guard B.first s := by
    refine .branch ⟨trivial,trivial⟩ (fun _ => boundary) ?_
    exact fun _ => .branch ⟨trivial,trivial⟩ (fun _ => .assign trivial (.label
      (copyLine a b lt hi (show s.regs R.out + (s.regs R.stop - s.regs R.start) +
        credit xs k e (s.regs R.p) ≤ 1835009 by omega) dec go))) (fun _ => .label newline)
  refine .branch ⟨trivial,trivial⟩ (fun _ => first) ?_
  iterate 2 refine fun _ => .branch ⟨trivial,trivial⟩ (fun _ => newline) ?_
  refine fun _ => .branch (by import_bounds) (fun _ => join) ?_
  exact fun _ => .branch (by import_bounds) (fun _ => newline) (fun _ => .label join)

theorem locals (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (row : Strip s t e) (go : Next (credit xs k e (s.regs R.p))) : Guard B.localLine t := by
  have lo := row.low; have lt := row.lt; have stop := row.stop; have hi := row.hi
  have pad := row.pad; have range := a.text.range
  have room := row.stable.room b
  have paid : 1 + (t.regs R.stop - t.regs R.start) + credit xs k e (t.regs R.p) ≤
      credit xs k e (s.regs R.p) := by
    unfold credit due; rw [ite_eq_left (show s.regs R.p < e by omega)]; split <;> omega
  have dec : credit xs k e (t.regs R.p) < credit xs k e (s.regs R.p) := by omega
  refine localLine (row.stable.live (a.suffix (by omega) hi)) (room.cut (Nat.le_of_lt dec))
    lt (by omega) ?_ ?_ dec go
  · obtain ⟨_,_,_,_,_,_,line⟩ := row.stable; omega
  · have := room.high; omega

end FormLang.Stage2.ImportsGuest.Safety
