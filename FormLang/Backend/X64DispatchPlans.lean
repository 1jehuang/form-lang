import FormLang.Backend.X64DispatchWrapper

/-! M6 comparison of the two production dispatcher generators after lowering
and SysV wrapping, on the same low-address machine. Cost is retired instructions
to RET, not time. The competing reload plan is never emitted for deployment. -/
namespace FormLang.Backend.X64.Dispatch.Low
open Isa Sys Architecture.BootDispatch

def reloadBody : List XInstr := [
  .leaS 14 15 7, .st 14 2, .leaS 14 15 6, .ld 0 14, .test 0, .jz 6,
  .leaS 14 15 6, .ld 11 14, .leaS 14 15 1, .st 14 11, .jmp 5,
  .leaS 14 15 7, .ld 10 14, .leaS 14 15 1, .st 14 10]

abbrev reloadCode := compile (gen (Architecture.BootDispatch.program .reload))

theorem competitor : fnCode reloadCode 0 = .ok (wrappedCode reloadBody) := rfl

theorem text_size : (fnCode code 0 >>= encodeAll).map ByteArray.size = .ok 73 ∧
    (fnCode reloadCode 0 >>= encodeAll).map ByteArray.size = .ok 87 := by
  constructor <;> rfl

private theorem readable {s a} (h : Hit s a true) : Hit s a false := by
  obtain ⟨lo,f,look,_,perm,addr⟩ := h
  refine ⟨lo,f,look,rfl,?_,addr⟩
  simp [X86.allowed] at perm ⊢
  grind

private theorem reload_run (t : XSt) (e : Entry t) :
    ∃ v, XSteps reloadBody 0 t reloadBody.length v (ticks (t.m.mem (8*t.r 6)) + 2) ∧
      v.m.mem = writes t ∧ Preserved t v ∧ v.r RSP = t.r RSP := by
  let c := 8*t.r 7
  let p := 8*t.r 6
  let d := 8*t.r 1
  let u := put (touch (t.set 14 c) c) c (t.r 2)
  let l := (touch (u.set 14 p) p).set 0 (t.m.mem p)
  let b := exec1 (.test 0) l
  have read : u.m.mem p = t.m.mem p := ite_eq_right (by unfold p c; have := e.sep; omega)
  have first : XSteps reloadBody 0 t 5 b 5 := by
    refine .step (i := .leaS 14 15 7) (pc' := 1) rfl rfl ?_
    rw [exec1, e.base, Nat.zero_add]
    refine .step (i := .st 14 2) (pc' := 2) rfl rfl ?_
    rw [store t 2 c e.current, set_r, ite_eq_right (by decide : (2:Nat) ≠ 14)]
    change XSteps reloadBody 2 u 5 b 3
    refine .step (i := .leaS 14 15 6) (pc' := 3) rfl rfl ?_
    rw [exec1, show u.r 15 = 0 from e.base, Nat.zero_add]
    refine .step (i := .ld 0 14) (pc' := 4) rfl rfl ?_
    rw [show 8 * u.r 6 = p by rfl, load u 0 p e.peer, read]
    exact .step (i := .test 0) (pc' := 5) rfl rfl .refl
  have flag : b.zf = decide (t.m.mem p = 0) := by
    change decide (l.r 0 = 0) = _
    simp [l]
  unfold ticks
  split <;> rename_i h
  · have j : next (.jz 6) 5 b = some 11 := by simp [next,flag,p,h]
    let y := (touch (b.set 14 c) c).set 10 (t.r 2)
    let z := put (touch (y.set 14 d) d) d (t.r 2)
    have tail : XSteps reloadBody 5 b 15 z 5 := by
      refine .step (i := .jz 6) rfl j (.step (i := .leaS 14 15 7) (pc' := 12) rfl rfl ?_)
      change XSteps reloadBody 12 (exec1 (.leaS 14 15 7) b) 15 z 3
      rw [exec1,show b.r 15 = 0 from e.base,Nat.zero_add]
      refine .step (i := .ld 10 14) (pc' := 13) rfl rfl ?_
      rw [show 8*b.r 7 = c by rfl,load b 10 c (readable e.current),
        show b.m.mem c = t.r 2 from ite_eq_left rfl]
      change XSteps reloadBody 13 y 15 z 2
      refine .step (i := .leaS 14 15 1) (pc' := 14) rfl rfl ?_
      rw [exec1,show y.r 15 = 0 from e.base,Nat.zero_add]
      refine .step (i := .st 14 10) rfl rfl ?_
      rw [show 8*y.r 1 = d by rfl,store y 10 d e.result]
      exact .refl
    exact ⟨z,first.trans tail,by rw [writes,pick,ite_eq_left h]; rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  · have j : next (.jz 6) 5 b = some 6 := by simp [next,flag,p,h]
    let y := (touch (b.set 14 p) p).set 11 (t.m.mem p)
    let z := put (touch (y.set 14 d) d) d (t.m.mem p)
    have tail : XSteps reloadBody 5 b 15 z 6 := by
      refine .step (i := .jz 6) rfl j (.step (i := .leaS 14 15 6) (pc' := 7) rfl rfl ?_)
      change XSteps reloadBody 7 (exec1 (.leaS 14 15 6) b) 15 z 4
      rw [exec1,show b.r 15 = 0 from e.base,Nat.zero_add]
      refine .step (i := .ld 11 14) (pc' := 8) rfl rfl ?_
      rw [show 8*b.r 6 = p by rfl,load b 11 p e.peer,show b.m.mem p = t.m.mem p from read]
      change XSteps reloadBody 8 y 15 z 3
      refine .step (i := .leaS 14 15 1) (pc' := 9) rfl rfl ?_
      rw [exec1,show y.r 15 = 0 from e.base,Nat.zero_add]
      refine .step (i := .st 14 11) (pc' := 10) rfl rfl ?_
      rw [show 8*y.r 1 = d by rfl,store y 11 d e.result]
      exact .step (i := .jmp 5) rfl rfl .refl
    exact ⟨z,first.trans tail,by rw [writes,pick,ite_eq_right h]; rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- Same entry state, same return address, same observable memory outside
save slots, and two fewer instructions along either branch. -/
theorem native_dominates {s : XSt} (e : WrappedEntry s) (rip : UInt64)
    (he : Hardware.SysVLeaf.entry (proj s rip)) :
    let ra := UInt64.ofNat (s.m.mem (s.r RSP))
    let n := 7 + ticks (s.m.mem (8*s.r 6)) + 6
    ∃ fast slow,
      XSteps Dispatch.program 0 s 24 fast n ∧
      XSteps (wrappedCode reloadBody) 0 s 28 slow (n+2) ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret fast) ra) ra ∧
      Hardware.SysVLeaf.returned (proj s rip) (proj (exec1 .ret slow) ra) ra ∧
      (∀ a, Outside s a → fast.m.mem a = writes s a ∧ slow.m.mem a = writes s a) := by
  intro ra n
  obtain ⟨fast,f,_,_,_,_,fr,fw,_⟩ := wrapped e rip he
  obtain ⟨slow,r,_,_,_,_,sr,sw,_⟩ := wrap_plan reloadBody (fun peer => ticks peer + 2)
    reload_run rfl e rip he
  have count : 7 + (ticks (s.m.mem (8*s.r 6)) + 2) + 6 = n + 2 := by unfold n; omega
  rw [count] at r
  exact ⟨fast,slow,f,r,fr,sr,fun a ha => ⟨fw a ha,sw a ha⟩⟩

end FormLang.Backend.X64.Dispatch.Low
