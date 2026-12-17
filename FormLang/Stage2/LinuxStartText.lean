import FormLang.Stage2.LinuxStartTextCopy
import FormLang.SelfHost

/-! Return from Linux launcher resource setup. The machine uses the same
immutable checked image for fetches and RX qword reads, distinct from the
ordinary mapped memory in `w`. No assumption on initial host RAM, the return
word, or the contents of envp is needed. For argc = 3, LEA computes the
address of envp[0] at the original process RSP + 40, not its contents. -/
namespace FormLang.Stage2.LinuxStart.Text
open Artifact (Bytes)
open Hardware MemoryAccess
open HostPort (Window Stack view fullWrite fullPut fullApart word_eq)
open LinuxExec (State)
open LinuxSeed (verify imageBase hostBase hostWords resourceWords hostText)
open SimdGuest.Host (lower)
open SelfHost (At)

variable {bs : Bytes} {w : Window} {x y z : State} {src : Nat} {ws : List Nat}

/-- Physical bytes outside the pushed RIP, envp slot and copied section
are unchanged. There is no permission to modify the word after the text. -/
def Frame (w : Window) (x y : State) (n : Nat) : Prop :=
  ∀ p, p ∉ w.ps (w.sp-8) → p ∉ w.ps (lower 65) →
    (∀ j, j < n → p ∉ w.ps (lower (300000+j))) → y.mem p = x.mem p

structure Output (w : Window) (x y : State) (ws : List Nat) : Prop where
  sp : (y.reg .rsp).toNat = w.sp
  base : (y.reg .r15).toNat = hostBase
  limit : (y.reg .r14).toNat = hostWords
  r8 : (y.reg .r8).toNat = 3
  df : y.df = false
  resources : At (view w y).mem 300000 ws
  envp : (view w y).mem 65 = w.sp+40
  bytes : Frame w x y ws.length
  frame : ∀ i, i < hostWords → i ≠ 65 → (i < 300000 ∨ 300000+ws.length ≤ i) →
    (view w y).mem i = (view w x).mem i

private theorem pop (stack : Stack w) (sp : (y.reg .rsp).toNat = w.sp-8)
    (resume : w.word y.mem (w.sp-8) = imageBase+0x15a) :
    LinuxExec.tick w.env 0x36d y .ret = some (0x15a,y.set .rsp (y.reg .rsp + 8)) := by
  have read : load w.env y.mem (y.reg .rsp).toNat 8 = .ok (imageBase+0x15a) := by
    rw [sp,load,stack.read,← resume]; rfl
  have finish : SysVLeaf.finish (y.sys 0x36d) (y.reg .rax) (UInt64.ofNat (imageBase+0x15a)) =
      (y.set .rsp (y.reg .rsp + 8)).sys 0x15a := by
    unfold SysVLeaf.finish State.sys
    congr 1
    funext r; cases r <;> rfl
  have back : X86Leaf.returnValue w.env y.mem (y.sys 0x36d) (y.reg .rax) =
      .ok ((y.set .rsp (y.reg .rsp + 8)).sys 0x15a) := by
    rw [← finish,X86Leaf.returnValue]
    change load w.env y.mem ((y.sys 0x36d).reg .rsp).toNat 8 = _ at read
    rw [read]; rfl
  simp only [LinuxExec.tick,back]
  simp only [Except.toOption,Bind.bind,Option.bind,State.sys,
    show (UInt64.ofNat (imageBase+0x15a)).toNat = imageBase+0x15a by decide,
    Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
  rfl

/-- Neither REP nor the envp store aliases any byte of the pushed RIP.
The memory load in RET will therefore return precisely the fall-through. -/
private theorem Copy.resume (h : Copy w x src ws y ws.length) (data : Payload bs src ws)
    (stack : Stack w) :
    w.word (w.put y.mem (lower 65) (w.sp+40)) (w.sp-8) = imageBase+0x15a := by
  have same : w.word y.mem (w.sp-8) = w.word (pushed w x).mem (w.sp-8) := by
    apply word_eq (w := w)
    exact fun p hp => h.frame p fun j hj mem => stack.ram _ (data.index hj) p mem hp
  rw [w.disjoint (fun p hp mem => stack.ram 65 (by decide) p mem hp),same]
  have len := ((resolve_ok_iff ..).mp stack.read).1
  change w.word (w.put x.mem (w.sp-8) (imageBase+0x15a)) (w.sp-8) = _
  rw [LinuxExec.Window.word,LinuxExec.Window.put,YmmMemory.decode_encode _ _ _ stack.distinct,len]
  rfl

theorem Copy.finish (h : Copy w x src ws y ws.length) (ok : verify bs = true)
    (stack : Stack w) (data : Payload bs src ws) (sp : (x.reg .rsp).toNat = w.sp) :
    ∃ z, Steps bs w.env 0x361 y 0x15a z 3 ∧ Output w x z ws := by
  let a := y.set .rax (UInt64.ofNat (w.sp+40))
  let b := {a with mem := w.put y.mem (lower 65) (w.sp+40)}
  let z := b.set .rsp (b.reg .rsp + 8)
  have slot : 65 < hostWords := by decide
  have ptr : (y.reg .rsp).toNat = w.sp-8 := by rw [h.sp,top stack sp]
  have fit : w.sp+40 < 2^64 := by have := w.canonical; omega
  have bytes : Frame w x z ws.length := by
    intro p notStack notEnv notText
    exact (encode_frame _ _ _ _ notEnv).trans
      ((h.frame p notText).trans (encode_frame _ _ _ _ notStack))
  refine ⟨z,?_,?_,h.base,h.limit,h.r8,h.df,?_,fullPut w slot y.mem (w.sp+40) fit,bytes,?_⟩
  · refine .step (op := .lea 24) (len := 5) (next := 0x366) (y := a) (fetched ok rfl) ?_ ?_
    · have room := stack.room
      unfold hostBase hostWords at room
      rw [tick,ptr,h.r8,show w.sp-8+8*3+24 = w.sp+40 by omega]
    refine .step (op := .save 0x208) (len := 7) (next := 0x36d) (y := b) (fetched ok rfl) ?_ ?_
    · have val : (a.reg .rax).toNat = w.sp+40 := Nat.mod_eq_of_lt fit
      rw [tick,show (a.reg .r15).toNat = hostBase from h.base,val,
        show (hostBase+0x208)%2^64 = lower 65 by decide,store,fullWrite w slot]; rfl
    exact one (op := .ret) (len := 1) ok rfl (pop (y := b) stack ptr (h.resume data stack))
  · change (y.reg .rsp + 8).toNat = _
    rw [h.sp,UInt64.sub_add_cancel,sp]
  · intro j hj
    exact (w.disjoint (fullApart w slot (data.index hj) (by omega)) y.mem (w.sp+40)).trans
      (h.copied j hj hj)
  · intro i hi ne outside
    apply word_eq (w := w)
    exact fun p hp => bytes p (stack.ram i hi p hp) (fullApart w slot hi ne p hp)
      (fun j hj => fullApart w (data.index hj) hi (by omega) p hp)

structure Result (bs : Bytes) (w : Window) (x y : State) : Prop
    extends Output w x y (resourceWords hostText) where
  steps : Steps bs w.env 0x155 x 0x15a y (7 + max 1 (resourceWords hostText).length)
  size : (resourceWords hostText).length ≤ 32768

/-- The 0x155 CALL to 0x349, the verified resource copy and the actual RET
back to 0x15a. Counts are sequential model steps, not clock cycles. -/
theorem start (ok : verify bs = true) (stack : Stack w)
    (sp : (x.reg .rsp).toNat = w.sp) (base : (x.reg .r15).toNat = hostBase)
    (limit : (x.reg .r14).toNat = hostWords) (r8 : (x.reg .r8).toNat = 3) (df : x.df = false) :
    ∃ y, Result bs w x y := by
  obtain ⟨src,data⟩ := payload ok
  obtain ⟨a,first,init⟩ := prepare ok stack data sp base limit r8 df
  obtain ⟨b,loop,copied⟩ := init.run ok data
  obtain ⟨y,last,out⟩ := copied.finish ok stack data sp
  refine ⟨y,out,?_,data.size⟩
  rw [show ∀ n : Nat, 7+n = (4+n)+3 from fun n => by omega]
  exact (first.trans loop).trans last

/-- The trailing NUL comes from the input view, not from an extra REP store. -/
theorem Result.sentinel (h : Result bs w x y)
    (zero : (view w x).mem (300000+(resourceWords hostText).length) = 0) :
    (view w y).mem (300000+(resourceWords hostText).length) = 0 := by
  have bound (n : Nat) (small : n ≤ 32768) : 300000+n < hostWords ∧ 300000+n ≠ 65 := by
    unfold hostWords; omega
  have b := bound _ h.size
  exact (h.frame _ b.1 b.2 (.inr (Nat.le_refl _))).trans zero

theorem Result.unique (h : Result bs w x y) (other : Result bs w x z) : y = z :=
  (h.steps.unique other.steps).2

end FormLang.Stage2.LinuxStart.Text
