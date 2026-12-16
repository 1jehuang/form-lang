import FormLang.Stage2.TermHeapAction

/-!
# Opening and closing actual context frames

The domain saved at `open` is reused under the restored floor. The two
close operations build different type jobs. Only Pi requires a sort,
whose operand level is combined with the *saved* level, not a new lookup.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermKernel

variable {s u : World} {σ : State} {d k : Nat} {ds : List Decl} {b : Binder}
  {bs : List Binder} {e : Entry} {es : List Entry}

private theorem open_shape (guard : σ.floor+2 ≤ σ.sp) :
    ∃ ds bs e es, σ = ⟨ds,bs,e :: es⟩ := by
  obtain ⟨ds,bs,_|⟨e,es⟩⟩ := σ
  · simp [State.sp] at guard; omega
  · exact ⟨_,_,_,_,rfl⟩

private theorem enter_regs (ds bs e es a v) :
    regs ⟨ds,⟨a,v,es⟩ :: bs,[]⟩ = (regs ⟨ds,bs,e :: es⟩).enter := by
  change Regs.mk _ _ (floorOf _) _ = Regs.mk _ _ (above (floorOf bs) (e :: es)-2) _
  simp only [regs,context_cons,State.sp,State.floor,
    List.length_nil,List.length_cons,List.map_cons,List.sum_cons,above,floorOf]
  congr 1 <;> omega

private theorem three (s p x y z) : (put3Low s p x y z).mem p = x ∧
    (put3Low s p x y z).mem (p+1) = y ∧ (put3Low s p x y z).mem (p+2) = z := by
  simp [put3Low,put2,put,Isa.upd]

private theorem entered (h : Layout s ⟨ds,bs,e :: es⟩ d) (depth : context bs < 74576)
    (level : e.type = .sort (levelAt s.mem (above (floorOf bs) es))) :
    Layout (opened s (regs ⟨ds,bs,e :: es⟩))
      ⟨ds,⟨e.term,levelAt s.mem (above (floorOf bs) es),es⟩ :: bs,[]⟩ d := by
  let p := above (floorOf bs) es
  have lo : 50000 ≤ context bs := Nat.le_add_right ..
  have w := put3Low_writes h.ready lo depth (floorOf bs) (s.mem p) (levelAt s.mem p)
  have facts := three s (context bs) (floorOf bs) (s.mem p) (levelAt s.mem p)
  have len : bs.length < 8192 := by unfold context at depth; omega
  have cap : ds.length ≤ 16384 := h.globalCap
  have room : above (floorOf bs) es ≤ 524284 := h.pop.space
  have top := h.stack.1
  have ty := top.type
  rw [level] at ty
  have stack : Between s (put3Low s (context bs) (floorOf bs) (s.mem p) (levelAt s.mem p))
      100000 (above (floorOf bs) es) := fun _ l h => w.frame _ (.inr (by omega)) (.inr (by omega))
  have base := floor_min bs
  have taller : floorOf bs ≤ above (floorOf bs) es := Nat.le_add_right ..
  unfold opened
  rw [show (regs ⟨ds,bs,e :: es⟩).sp - 2 = p by
    change above (floorOf bs) (e :: es) - 2 = p
    rw [above_cons,Nat.add_sub_cancel]]
  refine ⟨w.ready,cap,len,?_,h.globals.old w.toOld ?_,
    ⟨⟨facts.1,?_,facts.2.2,ty.level h.ready.heap,h.stack.2.old w.toOld ?_⟩,
      h.frames.old w.toOld ?_ ?_⟩,trivial⟩
  · change floorOf (_ :: bs) ≤ _
    rw [floor_cons]; exact room
  · change Between _ _ 10000 (TermCompact.root (ds.length+ds.length))
    intro a l hi; unfold TermCompact.root at hi
    exact w.frame _ (.inl (by omega)) (.inl (by omega))
  · change Rep _ ((put3Low s (context bs) (floorOf bs) (s.mem p) (levelAt s.mem p)).mem
      (context bs+1)) _
    rw [facts.2.1]; exact top.term.old w.toOld
  · exact fun _ l hi => stack _ (Nat.le_trans base l) hi
  · change Between _ _ 50000 (context bs)
    exact fun _ l hi => w.frame _ (.inl (by omega)) (.inl hi)
  · exact fun _ l hi => stack _ l (Nat.lt_of_lt_of_le hi taller)

theorem bind_action (h : Layout s σ d) (cap : σ.sp ≤ 524282) (guard : σ.floor+2 ≤ σ.sp)
    (depth : context σ.binders < 74576) (sort : s.mem (s.mem (σ.sp-2+1)) = 0) :
    Reflects s σ 3 0 (opened s (regs σ)) (regs σ).enter d := by
  obtain ⟨ds,bs,⟨a,t⟩,es,rfl⟩ := open_shape guard
  change context bs < 74576 at depth
  change s.mem (s.mem (above (floorOf bs) (⟨a,t⟩ :: es)-2+1)) = 0 at sort
  rw [above_cons,Nat.add_sub_cancel] at sort
  have level : t = .sort (levelAt s.mem (above (floorOf bs) es)) := h.stack.1.type.asSort sort
  have len : bs.length < 8192 := by unfold context at depth; omega
  have lo : 50000 ≤ context bs := Nat.le_add_right ..
  let r := regs ⟨ds,bs,⟨a,t⟩ :: es⟩
  have w := put3Low_writes h.ready lo depth r.floor (s.mem (r.sp-2)) (levelAt s.mem (r.sp-2))
  exact w.reflects (by omega) (by omega) (step_iff.mpr ⟨cap,by
    simp [TermKernel.dispatch,State.bind,level,len]⟩) (enter_regs _ _ _ _ _ _) (entered h depth level)

private theorem close_shape (ctx : context σ.binders ≠ 50000) (only : σ.sp = σ.floor+2) :
    ∃ ds b bs e, σ = ⟨ds,b :: bs,[e]⟩ := by
  obtain ⟨ds,bs,es⟩ := σ
  cases bs with
  | nil => exact False.elim (ctx rfl)
  | cons b bs =>
    have size : es.length = 1 := by simp only [State.sp] at only; omega
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp size
    exact ⟨_,_,_,_,rfl⟩

private theorem exit_regs (frame : Frame s bs b) (ds e y) :
    regs ((State.mk ds bs b.saved).push y) = (regs ⟨ds,b :: bs,[e]⟩).exit s.mem := by
  rw [regs_push]
  change Regs.mk _ (context bs) (floorOf bs) (above (floorOf bs) b.saved+2) =
    Regs.mk _ (context (b :: bs)-3) (s.mem (context (b :: bs)-3)) (above (floorOf (b :: bs)) [e])
  rw [context_cons,Nat.add_sub_cancel,frame.prior,floor_cons]
  rfl

private theorem close_args {p q t : Nat} {x y : Term} (l : Rep s p x) (r : Rep s q y)
    (lo : 2 ≤ t) (hi : t ≤ 4) : Admissible s.len (.intern ⟨t,p,q⟩) :=
  ⟨hi,by simp only [ite_eq_right (Nat.not_lt_of_ge lo)]; exact ⟨l.ptr,r.ptr⟩⟩

private theorem restored (s : World) (ds b bs e) (tag : Nat) :
    closeJob s.mem (regs ⟨ds,b :: bs,[e]⟩) tag =
      .intern ⟨tag,s.mem (context bs+1),s.mem (floorOf (b :: bs))⟩ := by
  simp only [closeJob,regs,context_cons,Nat.add_sub_cancel]; rfl

private theorem pi_level (frame : Frame s bs b) (ds e) :
    piCont s.mem (regs ⟨ds,b :: bs,[e]⟩) =
      sortCont (piLevel b.level (levelAt s.mem (floorOf (b :: bs)))) := by
  simp only [piCont,regs,context_cons,Nat.add_sub_cancel,frame.sort,piLevel,Nat.max_def]
  change sortCont (if levelAt s.mem (floorOf (b :: bs)) = 0 then _ else _) = _
  split
  · rename_i zero; exact congrArg sortCont zero
  · rfl

theorem pi_action (h : Layout s σ d) (cap : σ.sp ≤ 524282)
    (ctx : context σ.binders ≠ 50000) (only : σ.sp = σ.floor+2)
    (sort : s.mem (s.mem (σ.floor+1)) = 0)
    (path : Push s σ.floor (piCont s.mem (regs σ)) (closeJob s.mem (regs σ) 2) u k) :
    Reflects s σ 4 0 u ((regs σ).exit s.mem) (d+k) := by
  obtain ⟨ds,b,bs,⟨x,t⟩,rfl⟩ := close_shape ctx only
  have frame := h.frames.1
  have top := h.stack.1
  let p := floorOf (b :: bs)
  let v := levelAt s.mem p
  have eq : t = .sort v := top.type.asSort sort
  have ty : Rep s (s.mem (p+1)) (.sort v) := by rw [← eq]; exact top.type
  have level : piLevel b.level v < 2^64 := by
    have := ty.level h.ready.heap
    have := frame.fits
    unfold piLevel; split <;> omega
  have next : Admissible s.len (.intern ⟨0,piLevel b.level v,0⟩) := by simp [Admissible,level]
  have hi : p ≤ 524282 := Nat.le_trans (floor_le_sp ⟨ds,b :: bs,[⟨x,t⟩]⟩) cap
  have lo : 100000 ≤ p := floor_min _
  rw [restored s ds b bs ⟨x,t⟩,pi_level frame] at path
  have post := path.returns h.ready lo hi (close_args frame.domain top.term (by decide) (by decide))
    next (fun _ _ _ => rfl)
  have dom := (frame.domain.stored h.ready.heap).old post.toOld
  have body := (top.term.stored h.ready.heap).old post.toOld
  let out : Entry := ⟨.pi b.domain x,.sort (piLevel b.level v)⟩
  have cell : Cells u p out := ⟨(post.term.make (.pi dom body)).rep,(post.type.make .sort).rep⟩
  have pos : (State.mk ds bs b.saved).sp = p := (floor_cons b bs).symm
  have w : Writes s u p (p+2) (d+k) := post.toWrites
  rw [← pos] at w cell hi
  exact w.reflects (by rw [pos]; omega) (by omega) (step_iff.mpr ⟨cap,by
    simp [TermKernel.dispatch,State.closePi,eq,State.push,out]⟩)
    (exit_regs frame _ _ out) (h.outside.push hi w cell)

theorem lam_action (h : Layout s σ d) (cap : σ.sp ≤ 524282)
    (ctx : context σ.binders ≠ 50000) (only : σ.sp = σ.floor+2)
    (path : Push s σ.floor ⟨3,context σ.binders-3,0,0⟩ (closeJob s.mem (regs σ) 3) u k) :
    Reflects s σ 5 0 u ((regs σ).exit s.mem) (d+k) := by
  obtain ⟨ds,b,bs,⟨x,t⟩,rfl⟩ := close_shape ctx only
  have frame := h.frames.1
  have top := h.stack.1
  let p := floorOf (b :: bs)
  have hi : p ≤ 524282 := Nat.le_trans (floor_le_sp ⟨ds,b :: bs,[⟨x,t⟩]⟩) cap
  have lo : 100000 ≤ p := floor_min _
  have bank : 9902 ≤ context bs+1 ∧ context bs+1 < 75000 := by
    have depth : (b :: bs).length ≤ 8192 := h.depth
    simp only [List.length_cons] at depth; unfold context; omega
  rw [restored s ds b bs ⟨x,t⟩] at path
  simp only [context_cons,Nat.add_sub_cancel] at path
  have post := path.returns h.ready lo hi (close_args frame.domain top.term (by decide) (by decide))
    (close_args (t := 2) frame.domain top.type (by decide) (by decide)) (by
      intro v _ same
      change some (Job.intern ⟨2,v.mem (context bs+1),v.mem (p+1)⟩) = _
      rw [same (context bs+1) (.inl bank) (by change context bs+1 ≠ p; omega),
        same (p+1) (.inr (by omega)) (by change p+1 ≠ p; omega)]; rfl)
  have dom := (frame.domain.stored h.ready.heap).old post.toOld
  have body := (top.term.stored h.ready.heap).old post.toOld
  have ty := (top.type.stored h.ready.heap).old post.toOld
  let out : Entry := ⟨.lam b.domain x,.pi b.domain t⟩
  have cell : Cells u p out := ⟨(post.term.make (.lam dom body)).rep,(post.type.make (.pi dom ty)).rep⟩
  have pos : (State.mk ds bs b.saved).sp = p := (floor_cons b bs).symm
  have w : Writes s u p (p+2) (d+k) := post.toWrites
  rw [← pos] at w cell hi
  exact w.reflects (by rw [pos]; omega) (by omega) (step_iff.mpr ⟨cap,rfl⟩)
    (exit_regs frame _ _ out) (h.outside.push hi w cell)

end FormLang.Stage2.TermHeap
