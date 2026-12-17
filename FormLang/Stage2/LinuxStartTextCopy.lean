import FormLang.Stage2.LinuxStartTextMachine

/-! The resource CALL and REP loop. The frame is bytewise relative to the
actual pushed state, so even a scattered stack word can be recovered later.
The source, destination and remaining count are tracked without wrap. -/
namespace FormLang.Stage2.LinuxStart.Text
open Artifact (Bytes)
open Hardware MemoryAccess
open HostPort (Window Stack view fullWrite fullPut fullApart)
open LinuxExec (State)
open LinuxSeed (verify imageBase hostBase hostWords)
open SimdGuest.Host (lower)

variable {bs : Bytes} {w : Window} {x y : State} {src i : Nat} {ws : List Nat}

def pushed (w : Window) (x : State) : State :=
  {x.set .rsp (x.reg .rsp - 8) with mem := w.put x.mem (w.sp-8) (imageBase+0x15a)}

theorem top (stack : Stack w) (sp : (x.reg .rsp).toNat = w.sp) :
    (x.reg .rsp - 8).toNat = w.sp-8 := by
  have room := stack.room
  unfold hostBase hostWords at room
  have le : (8 : UInt64) ≤ x.reg .rsp := by change 8 ≤ (x.reg .rsp).toNat; omega
  rw [UInt64.toNat_sub_of_le _ _ le,sp]; rfl

private theorem push (stack : Stack w) (sp : (x.reg .rsp).toNat = w.sp) :
    HostPort.call w.env 0x155 x 0x1ef = some (0x349,pushed w x) := by
  unfold HostPort.call
  change ((store w.env x.mem (x.reg .rsp - 8).toNat 8 (imageBase+0x15a)).toOption.bind _) = _
  rw [top stack sp,store,stack.write]; rfl

/-- After exactly `i` MOVSQ stores, including the entry and the fall-through. -/
structure Copy (w : Window) (x : State) (src : Nat) (ws : List Nat) (y : State) (i : Nat) : Prop where
  sp : y.reg .rsp = x.reg .rsp - 8
  base : (y.reg .r15).toNat = hostBase
  limit : (y.reg .r14).toNat = hostWords
  r8 : (y.reg .r8).toNat = 3
  df : y.df = false
  count : (y.reg .rcx).toNat = ws.length-i
  si : (y.reg .rsi).toNat = src+8*i
  di : (y.reg .rdi).toNat = lower (300000+i)
  copied : ∀ j (hj : j < ws.length), j < i → (view w y).mem (300000+j) = ws[j]
  frame : ∀ p, (∀ j, j < i → p ∉ w.ps (lower (300000+j))) → y.mem p = (pushed w x).mem p

theorem Payload.index (data : Payload bs src ws) (hi : i < ws.length) :
    300000+i < hostWords := by
  have := data.size
  unfold hostWords; omega

/-- The two checked absolute loads supply the register values, not premises
on the process state. The following MOV writes EDI with a zero extension. -/
theorem prepare (ok : verify bs = true) (stack : Stack w) (data : Payload bs src ws)
    (sp : (x.reg .rsp).toNat = w.sp) (base : (x.reg .r15).toNat = hostBase)
    (limit : (x.reg .r14).toNat = hostWords) (r8 : (x.reg .r8).toNat = 3) (df : x.df = false) :
    ∃ y, Steps bs w.env 0x155 x 0x35e y 4 ∧ Copy w x src ws y 0 := by
  let a := (pushed w x).set .rsi (UInt64.ofNat src)
  let b := a.set .rcx (UInt64.ofNat ws.length)
  let y := b.set .rdi 0x10249f00
  have small : src < 2^64 := by
    have := data.endOfFile
    have below := data.below
    unfold hostBase at below; omega
  have size := data.size
  refine ⟨y,?_,rfl,base,limit,r8,df,Nat.mod_eq_of_lt (by omega : ws.length < 2^64),
    Nat.mod_eq_of_lt small,rfl,fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ => rfl⟩
  refine .step (op := .call 0x1ef) (len := 5) (fetched ok rfl) (push stack sp) ?_
  refine .step (op := .absolute .rsi (imageBase+0x400)) (len := 8) (next := 0x351)
    (y := a) (fetched ok rfl) ?_ ?_
  · rw [tick,data.ptr]; rfl
  refine .step (op := .absolute .rcx (imageBase+0x408)) (len := 8) (next := 0x359)
    (y := b) (fetched ok rfl) ?_ ?_
  · rw [tick,data.count]; rfl
  exact one (op := .movEdi 0x10249f00) (len := 5) ok rfl rfl

private theorem Copy.write (h : Copy w x src ws y i) (ok : verify bs = true)
    (data : Payload bs src ws) (lt : i < ws.length) :
    ∃ z, Steps bs w.env 0x35e y (if i+1 = ws.length then 0x361 else 0x35e) z 1 ∧
      Copy w x src ws z (i+1) := by
  let c := y.reg .rcx - 1
  let s := y.reg .rsi + 8
  let d := y.reg .rdi + 8
  let z := {((y.set .rcx c).set .rsi s).set .rdi d with
    mem := w.put y.mem (lower (300000+i)) ws[i]}
  have loc := data.index lt
  have cnt := h.count
  have le : (1 : UInt64) ≤ y.reg .rcx := by change 1 ≤ (y.reg .rcx).toNat; omega
  have nz : y.reg .rcx ≠ 0 := by
    intro bad; rw [bad] at le; exact (by decide : ¬(1 : UInt64) ≤ 0) le
  have count : c.toNat = ws.length-(i+1) := by
    unfold c
    rw [UInt64.toNat_sub_of_le _ _ le,cnt]; change ws.length-i-1 = _; omega
  have srcNext : s.toNat = src+8*(i+1) := by
    have := data.endOfFile
    have below := data.below
    unfold hostBase at below
    unfold s
    rw [UInt64.toNat_add,h.si,Nat.mod_eq_of_lt]
    · change _ + 8 = _; omega
    · change _ + 8 < _; omega
  have dstNext : d.toNat = lower (300000+(i+1)) := by
    unfold hostWords at loc
    unfold d
    rw [UInt64.toNat_add,h.di,Nat.mod_eq_of_lt]
    · unfold lower; change _ + 8 = _; omega
    · unfold lower hostBase; change _ + 8 < _; omega
  refine ⟨z,?_,h.sp,h.base,h.limit,h.r8,h.df,count,srcNext,dstNext,?_,?_⟩
  · apply one (op := .movsq) (len := 3) ok rfl
    have done : c = 0 ↔ i+1 = ws.length := by
      rw [← UInt64.toNat_inj,count]; change _ = 0 ↔ _; omega
    have put (v : Nat) : store w.env y.mem (lower (300000+i)) 8 v =
        .ok (w.put y.mem (lower (300000+i)) v) := by rw [store,fullWrite w loc]; rfl
    simp only [tick,movsq,ite_eq_right nz,h.si,data.read i lt,h.di,h.df,Bool.false_eq_true,ite_false,put]
    change some (if c = 0 then 0x361 else 0x35e,z) = _
    simp only [done]
  · intro j hj earlier
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ earlier) with before | eq
    · exact (w.disjoint (fullApart w loc (data.index hj) (by omega)) y.mem ws[i]).trans
        (h.copied j hj before)
    · subst j
      exact fullPut w loc y.mem ws[i] (data.small _ (List.getElem_mem lt))
  · intro p outside
    exact (encode_frame _ _ _ _ (outside i (by omega))).trans (h.frame p fun j hj => outside j (by omega))

private theorem Copy.rest (h : Copy w x src ws y i) (ok : verify bs = true)
    (data : Payload bs src ws) (le : i ≤ ws.length) :
    ∃ z, Steps bs w.env (if i = ws.length then 0x361 else 0x35e) y 0x361 z (ws.length-i) ∧
      Copy w x src ws z ws.length := by
  induction remaining : ws.length-i generalizing i y with
  | zero =>
    have : i = ws.length := by omega
    subst i; rw [ite_eq_left rfl]; exact ⟨_,.refl,h⟩
  | succ n ih =>
    have lt : i < ws.length := by omega
    obtain ⟨u,first,next⟩ := h.write ok data lt
    obtain ⟨z,rest,done⟩ := ih next lt (by omega)
    rw [ite_eq_right (Nat.ne_of_lt lt),Nat.add_comm n 1]
    exact ⟨z,first.trans rest,done⟩

/-- A zero count still executes REP once, without reading or writing data.
For positive counts the last decrement itself causes fall-through. -/
theorem Copy.run (h : Copy w x src ws y 0) (ok : verify bs = true) (data : Payload bs src ws) :
    ∃ z, Steps bs w.env 0x35e y 0x361 z (max 1 ws.length) ∧ Copy w x src ws z ws.length := by
  by_cases empty : ws.length = 0
  · have zero : y.reg .rcx = 0 := by rw [← UInt64.toNat_inj,h.count,empty]; rfl
    rw [empty]
    refine ⟨y,one (op := .movsq) (len := 3) ok rfl ?_,h⟩
    rw [tick,movsq,ite_eq_left zero]; rfl
  · have run := h.rest ok data (Nat.zero_le _)
    rw [ite_eq_right (Ne.symm empty),Nat.sub_zero] at run
    rw [Nat.max_eq_right (by omega : 1 ≤ ws.length)]
    exact run

end FormLang.Stage2.LinuxStart.Text
