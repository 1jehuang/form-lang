import FormLang.Architecture.BootStackSafety

/-! Direct data operands of the normalized interrupt and dispatcher. Memory in
`XSt` is word-valued at byte addresses. We project aligned words into bytes,
not eight independent executions. Hook bodies are outside this footprint. -/
namespace FormLang.Architecture.BootIRQAccess
open BootInterrupt BootPair BootWrapped BootStackSafety Backend.X64 Backend.X64.Dispatch
open Sys.KBootPages (Tenant root privateByte)

/-- The two shared pointers and the job-local fields used here. -/
inductive Control : Nat → Prop where
  | active : Control current
  | next : Control (8*result)
  | live (i : Bool) : Control (8*slot i)
  | cr3 (i : Bool) : Control (token i+8)
  | peer (i : Bool) : Control (token i+16)
  | budget (i : Bool) : Control (token i+40)

theorem Control.bounds {a} (h : Control a) :
    a % 8 = 0 ∧ a+8 ≤ X86.KBASE ∧ a/4096 = (a+7)/4096 ∧
    ((current ≤ a ∧ a+8 ≤ 8*result+8) ∨ ∃ i, token i ≤ a ∧ a+8 ≤ token i+48) := by
  cases h with
  | active | next => exact ⟨by decide,by decide,by decide,.inl (by decide)⟩
  | live i | cr3 i | peer i | budget i =>
    refine ⟨?_,?_,?_,.inr ⟨i,?_⟩⟩ <;> cases i <;> decide

structure Protected (p : Nat) : Prop where
  low : p < X86.KBASE
  kernel : 0x101000 ≤ p ∧ p < 0x200000
  tables : ∀ t, p < root t * 4096 ∨ (root t + 4)*4096 ≤ p
  payload : ∀ t, ¬ privateByte t p
  stackGap : ∀ i, p < stack i - 48 ∨ frame i + 176 ≤ p

theorem Control.byte {a} (h : Control a) (d : Nat) (hd : d < 8) : Protected (a+d) := by
  obtain ⟨_,low,_,region⟩ := h.bounds
  have loc : (0x101128 ≤ a ∧ a ≤ 0x101130) ∨ (0x109000 ≤ a ∧ a ≤ 0x109028) ∨
      (0x113000 ≤ a ∧ a ≤ 0x113028) := by
    rcases region with shared | ⟨i,job⟩
    · simp [current,result] at shared; omega
    · cases i <;> simp [token] at job <;> omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro t; cases t <;> simp [root] <;> omega
  · intro t; cases t <;> simp [privateByte,root] <;> omega
  · intro i
    have gap : (0x109030 ≤ stack i - 48 ∧ frame i + 176 ≤ 0x113000) ∨
        0x113030 ≤ stack i - 48 := by cases i <;> decide
    omega

theorem Control.no_user_walk {b : ByteArray} (cert : PairedImage.accept b = true)
    {a} (h : Control a) (d : Nat) (hd : d < 8) (t : Tenant) (op v) :
    ¬ Sys.KBootPages.Walk b (Sys.KBootPages.jobCR3 b t / 4096) op v (a+d) := by
  have admitted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have check := (Bool.and_eq_true_iff.mp admitted).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at admitted
  rw [admitted.2 t (by cases t <;> simp), Nat.mul_div_cancel _ (by decide)]
  intro walk
  rcases Sys.KBootPages.confinement check t op v _ walk with code | data
  · exact Nat.not_le.mpr (h.byte d hd).kernel.2 code.1
  · exact (h.byte d hd).payload t data.1

def Access (x : XSt) (a : Nat) (w : Bool) :=
  Control a ∧ ∀ d, d < 8 → Low.Hit x.m (a+d) w

theorem Access.translate {x a w} (h : Access x a w) (d) (hd : d < 8) :
    X86.xlate x.m (a+d) w = (some (a+d),x.m.tlb,0,x.m.mem) := Low.translate (h.2 d hd)

theorem Control.access {x : XSt} {a w} (h : Control a) (hit : Low.Hit x.m a w) : Access x a w := by
  refine ⟨h,fun d hd => same_page hit (h.byte d hd).low ?_⟩
  have page := h.bounds.2.2.1
  unfold X86.vpn; omega

theorem control_access {x i} (ctx : Context x i) {a} (h : Control a) (w : Bool) : Access x a w := by
  apply h.access
  cases h with
  | active => exact same_page (ctx.resultPage w) (by decide) (by decide)
  | next => exact ctx.resultPage w
  | live j => exact ctx.jobs j w
  | cr3 j | peer j | budget j => apply same_page (ctx.jobs j w) <;> cases j <;> decide

/-- Use the actual job pointer loaded from `current`, including after trace.
The final peer read is justified even when retirement invokes service. -/
theorem handler_access {x i} (entry : Incoming x i) (trace service : Hook) :
    let y := save x
    let a := y.set 3 (y.m.mem current)
    let z := if route a = .timer then a else trace.run a
    let t := service.run (classify z)
    Access y current false ∧ Access a (a.r 3+8) false ∧
    Access z (z.r 3+16) false ∧ (∀ w, Access z (z.r 3+40) w) ∧
    Access t (t.r 3+16) false ∧ z.r 3 = token i ∧
    z.m.mem (z.r RSP+120) = x.m.mem (x.r RSP) := by
  have saved := save_correct entry
  generalize save x = y at saved ⊢
  intro _ a z t
  have job : a.r 3 = token i := saved.active
  have b : Boundary z i := (classify_saved saved trace).1
  have peer : Access z (z.r 3+16) false := by
    rw [b.job]; exact control_access b.toContext (.peer i) _
  refine ⟨control_access saved.toContext .active _,?_,peer,?_,?_,b.job,?_⟩
  · rw [job]; exact control_access (x := a) ⟨saved.stackPage,saved.jobs,saved.resultPage⟩ (.cr3 i) _
  · rw [b.job]; exact control_access b.toContext (.budget i)
  · have post : Access (classify z) ((classify z).r 3+16) false := by
      unfold classify charge; dsimp only; split <;> exact ⟨peer.1,peer.2⟩
    unfold t; rw [service.job]
    exact ⟨post.1,fun d hd => (service.stable _).hit (post.2 d hd)⟩
  · have sp : a.r RSP = frame i := saved.sp
    have vec : a.m.mem (a.r RSP+120) = x.m.mem (x.r RSP) := by
      rw [sp]; exact saved.fields 0
    unfold z; split
    · exact vec
    · rw [trace.sp,trace.fields _ _ (by decide),vec]

/-- Little-endian byte at offset `d` of the low 64 bits. -/
def lane (v d : Nat) := UInt8.ofNat (v / 256^d)

def byteAt (x : XSt) (p : Nat) := lane (x.m.mem (8*(p/8))) (p%8)

theorem Control.project {a} (h : Control a) (x : XSt) (d : Nat) (hd : d < 8) :
    byteAt x (a+d) = lane (x.m.mem a) d := by
  have align := h.bounds.1
  unfold byteAt
  rw [show 8*((a+d)/8) = a by omega,show (a+d)%8 = d by omega]

/-- The full frame rule, including unlisted peer fields. No positivity
assumption: a zero timer budget wraps according to `dec`. -/
theorem charge_bytes {x i} (h : Boundary x i) (p : Nat) :
    let q := token i+40
    byteAt (charge x) p = if x.m.mem (x.r RSP+120) = 32 ∧ q ≤ p ∧ p < q+8 then
      lane (dec (x.m.mem q)) (p-q) else byteAt x p := by
  intro q
  have align : q % 8 = 0 := (Control.budget i).bounds.1
  unfold charge
  split
  · rename_i timer
    rw [h.job]
    by_cases inside : q ≤ p ∧ p < q+8
    · rw [ite_eq_left ⟨timer,inside⟩]
      unfold byteAt
      rw [setM_mem,X86.upd,ite_eq_left (show 8*(p/8) = q by omega),show p%8 = p-q by omega]
    · rw [ite_eq_right (fun h => inside h.2)]
      unfold byteAt
      rw [setM_mem,X86.upd,ite_eq_right (show 8*(p/8) ≠ q by omega)]
  · rename_i sync; rw [ite_eq_right (fun h => sync h.1)]

theorem peer_preserved {x i} (h : Boundary x i) (p : Nat)
    (lo : token (!i) ≤ p) (hi : p < token (!i)+16384) :
    byteAt (charge x) p = byteAt x p := by
  have gap : token i+48 ≤ token (!i) ∨ token (!i)+16384 ≤ token i := by cases i <;> decide
  rw [charge_bytes h,ite_eq_right (by omega)]

private theorem save_control {x i} (h : Incoming x i) {a} (c : Control a) :
    (save x).m.mem a = x.m.mem a := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have len : 8*regs.length = 120 := rfl
  have hits (k) (hk : k < regs.length) : Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    change k < 15 at hk
    have slot : Slot i (14-k) ((cld x).r RSP - 8*(k+1)) := by unfold Slot; omega
    exact slot.hits (h.stackPage true) 0 (by decide)
  have gap := (c.byte 0 (by decide)).stackGap i
  have top := (layout i).2.2.2.1
  have rest := (Low.pushes regs (cld x) (by decide) (by omega) hits).2.2.1
  rw [sp,len] at rest
  unfold save
  exact rest a (by omega)

/-- From normalized entry through classification, before any optional
end-service hook. In particular every peer control word survives. -/
theorem timer_effect {x i} (h : Incoming x i) (timer : x.m.mem (x.r RSP) = 32)
    {a} (c : Control a) (d : Nat) (hd : d < 8) :
    let y := save x
    let z := y.set 3 (y.m.mem current)
    route z = .timer ∧ byteAt (classify z) (a+d) =
      if a = token i+40 then lane (dec (x.m.mem a)) d else byteAt x (a+d) := by
  have saved := save_correct h
  have pre := save_control h c
  generalize save x = y at saved pre ⊢
  intro _ z
  have job : z.r 3 = token i := saved.active
  have vec : z.m.mem (z.r RSP+120) = 32 := by
    rw [show z.r RSP = frame i from saved.sp]; exact (saved.fields 0).trans timer
  refine ⟨by rw [route,ite_eq_left vec],?_⟩
  rw [c.project _ d hd,c.project x d hd]
  change lane ((charge z).m.mem a) d = _
  rw [charge,ite_eq_left vec,job,setM_mem,X86.upd]
  change lane (if a = token i+40 then dec (y.m.mem (token i+40)) else y.m.mem a) d = _
  split
  · rename_i eq; rw [← eq,pre]
  · rw [pre]

/-- After the hooks, CALL and the native wrapper can change only the live
caller slot and shared result among control words. The peer slot still holds
its pre-interrupt value. Metadata not covered by the hook contracts is framed
relative to `u`, not `x`. -/
theorem dispatch_access {b : ByteArray} (cert : PairedImage.accept b = true)
    {x i} (entry : Incoming x i) (trace service : Hook) :
    let c := BootCallSite.service
    let own := resume i (decision x i)
    let peer := x.m.mem (8*slot (!i))
    let selected := BootDispatch.pick own peer
    BootCallSite.decode (b.extract 0x1310 0x1337) = some c ∧
    ∃ u z, handler trace service x = some u ∧
      let s := BootCallSite.issue c u
      XSteps program 0 s 24 z (7 + ticks peer + 6) ∧
      Access s (8*s.r 7) true ∧ Access s (8*s.r 6) false ∧ Access s (8*s.r 1) true ∧
      Access z c.reload false ∧
      (∀ a, Control a → ∀ d, d < 8 → byteAt z (a+d) =
        if a = 8*result then lane selected d else
        if a = 8*slot i then lane own d else byteAt u (a+d)) ∧
      (∀ d, d < 8 → byteAt z (8*slot (!i)+d) = byteAt x (8*slot (!i)+d)) := by
  intro c own peer selected
  obtain ⟨u,ok,ready,slots⟩ := to_call entry trace service
  obtain ⟨args,en,sv,_,mem,read⟩ := BootCallSite.prepare ready
  have sp := (BootCallSite.issued ready).2.1
  refine ⟨(BootCallSite.linked cert).1,u,?_⟩
  unfold c
  generalize BootCallSite.issue BootCallSite.service u = s at args en sv mem read sp ⊢
  obtain ⟨z,run,_,_,_,_,_,writes,hits⟩ := Low.wrapped en _ sv
  have cur : s.r 7 = slot i := args.1
  have other : s.r 6 = slot (!i) := args.2.1
  have val : s.r 2 = own := args.2.2.1
  have dst : s.r 1 = result := args.2.2.2
  have ptr : s.m.mem (8*s.r 6) = peer := by
    have ne : 8*slot (!i) ≠ stack i := by cases i <;> decide
    rw [other,mem,X86.upd,ite_eq_right ne,slots]
  rw [ptr] at run
  have effect (a) (h : Control a) : z.m.mem a =
      if a = 8*result then selected else if a = 8*slot i then own else u.m.mem a := by
    have gap := (h.byte 0 (by decide)).stackGap i
    have top := (layout i).2.2.2.1
    have out : Low.Outside s a := by unfold Low.Outside; rw [sp]; omega
    rw [writes a out,Low.writes,ptr,cur,val,dst,mem]
    simp only [X86.upd,ite_eq_right (show a ≠ stack i by omega)]
    rfl
  refine ⟨z,ok,run,?_,?_,?_,Control.next.access (hits _ _ read),?_,?_⟩
  · rw [cur]; exact (Control.live i).access (cur ▸ en.current)
  · rw [other]; exact (Control.live (!i)).access (other ▸ en.peer)
  · rw [dst]; exact Control.next.access (dst ▸ en.dest)
  · intro a h d hd
    rw [h.project z d hd,h.project u d hd,effect a h]
    split <;> first | rfl | split <;> rfl
  · intro d hd
    have h := Control.live (!i)
    have no : 8*slot (!i) ≠ 8*result := by cases i <;> decide
    have diff : 8*slot (!i) ≠ 8*slot i := by cases i <;> decide
    rw [h.project z d hd,h.project x d hd,effect _ h,ite_eq_right no,ite_eq_right diff,slots]

private theorem kept {x i u} (h : Incoming x i) (irq : x.m.mem (x.r RSP) = 32)
    (live : decision x i = true) {trace service : Hook} (ok : handler trace service x = some u)
    {a} (c : Control a) (d : Nat) (hd : d < 8) :
    byteAt u (a+d) = if a = token i+40 then lane (dec (x.m.mem a)) d else byteAt x (a+d) := by
  obtain ⟨cs,rsp,root⟩ := guards ok
  obtain ⟨v,call,ready,_⟩ := to_call h trace service
  have arg := ready.tokenArg
  rw [Option.some.inj (call.symm.trans ok),live] at arg
  have nz : u.r 2 ≠ 0 := by rw [arg]; cases i <;> decide
  obtain ⟨path,effect⟩ := timer_effect h irq c d hd
  unfold handler at ok
  generalize save x = y at ok rsp root path effect
  let z := y.set 3 (y.m.mem current)
  have sp : z.r RSP = z.r 3 + 0x3f50 := rsp
  have cr : z.m.cr3 = z.m.mem (z.r 3+8) := root
  unfold z at sp cr
  simp only [cs,sp,cr,path,beq_self_eq_true,ite_true] at ok
  change some (finish service (classify z)) = some u at ok
  rw [← Option.some.inj ok] at nz ⊢
  unfold finish at nz ⊢
  split
  · rename_i off; rw [ite_eq_left off] at nz; exact False.elim (nz rfl)
  · exact effect

/-- No hook assumptions beyond the existing interface: a retained timer
skips both hooks, so the complete control effect refers to entry memory. -/
theorem timer_dispatch {b : ByteArray} (cert : PairedImage.accept b = true)
    {x i} (h : Incoming x i) (irq : x.m.mem (x.r RSP) = 32)
    (live : decision x i = true) (trace service : Hook) :
    let peer := x.m.mem (8*slot (!i))
    ∃ u z, handler trace service x = some u ∧
      XSteps program 0 (BootCallSite.issue BootCallSite.service u) 24 z (7 + ticks peer + 6) ∧
      ∀ a, Control a → ∀ d, d < 8 → byteAt z (a+d) =
        if a = 8*result then lane (BootDispatch.pick (token i) peer) d else
        if a = 8*slot i then lane (token i) d else
        if a = token i+40 then lane (dec (x.m.mem a)) d else byteAt x (a+d) := by
  obtain ⟨_,u,z,ok,run,_,_,_,_,effect,_⟩ := dispatch_access cert h trace service
  refine ⟨u,z,ok,run,?_⟩
  intro a c d hd
  rw [effect a c d hd,kept h irq live ok c d hd,live]
  rfl

end FormLang.Architecture.BootIRQAccess
