import FormLang.Architecture.BootGuestReturn

/-! Finite first-job guest traces with linked vector-32 interruptions. The
trap and guest machine views are related at each boundary, not identified.
Only guest instructions count against the service budget. -/
namespace FormLang.Architecture.BootPauseChain
open Backend.X64 Guest Guest.Low BootInterrupt BootRestore BootGuestReturn
open Sys KInvoke KService PairedService

/-- The recorded return is the output of the linked restore bytes. No
restored RIP, live-register relation or guest simulation is a premise. -/
def Timer (b : ByteArray) (x : XSt) (p : Nat) (v : X86Trap.St) : Prop :=
  ∃ u gf r irq z scratch, AtPC u x p ∧ BootTSS.launch b = some r ∧
    BootIDT.invoke b 32 false (BootImageEntry.prepare b) false
      (BootTSS.setStack r u) gf = some irq ∧
    Interval false (save irq) z ∧ BootRestore.execute b (view z false scratch) = some v

/-- Instructions use the guest ISA. Each timer may change the resumed user
memory and translation, subject only to the private payload and cached hit.
The last two indices count guest retirements and timer returns separately. -/
inductive Chain (b : ByteArray) (n : Nat) : Int → XSt → Int → XSt → Nat → Nat → Prop where
  | refl {p x} : Chain b n p x p x 0 0
  | step {p x i r q z k a} : fetchX guestProgram p = some i → next i p x = some r →
      Chain b n r (exec1 i x) q z k a → Chain b n p x q z (k+1) a
  | timer {p x v m q z k a} : Timer b x p v → Hit .a m →
      (∀ j, j < n → x.m.mem (Placement.dataPA .a + 24 + 8*j) =
        m.mem (Placement.dataPA .a + 24 + 8*j)) →
      Chain b n p (resume v m) q z k a → Chain b n p x q z k (a+1)

/-- Determinism of launch, delivery and restore forces the recorded return
itself (not just some good choice of return) to decode and refine. -/
theorem Timer.refines {b x p v} (timer : Timer b x p v) (cert : PairedImage.accept b)
    {m n} (hit : Hit .a m) (words : ∀ j, j < n →
      x.m.mem (Placement.dataPA .a + 24 + 8*j) = m.mem (Placement.dataPA .a + 24 + 8*j)) :
    v.rip = address p ∧ X86Trap.cpl v = 3 ∧ (resume v m).r RSP = x.r RSP ∧
    (∃ i, fetchX guestProgram p = some i ∧
      dec (((b.extract 0x19050 (0x19050+370)).data.toList.map UInt8.toNat).drop
        (v.rip - 0x200050)) = some (withRel (relAt Invoke.program (7+p) i) i,blen i)) ∧
    Guest.Resume.Trace .a n p x p (resume v m) 0 := by
  obtain ⟨u,gf,r,irq,z,scratch,start,launch,gate,interval,restore⟩ := timer
  obtain ⟨_,_,launch',gate',post⟩ := pause_trace cert start gf
  cases Option.some.inj (launch.symm.trans launch')
  cases Option.some.inj (gate.symm.trans gate')
  obtain ⟨_,i,run,rip,cpl,fetch,decode,ok⟩ := post z interval scratch
  cases Option.some.inj (restore.symm.trans run)
  exact ⟨rip,cpl,(ok m n hit words).1,⟨i,fetch,decode⟩,(ok m n hit words).2⟩

private theorem append {n p x q y k r z l}
    (h : Guest.Resume.Trace .a n p x q y k) (t : Guest.Resume.Trace .a n q y r z l) :
    Guest.Resume.Trace .a n p x r z (k+l) := by
  induction h with
  | refl => simpa using t
  | pause a _ ih => exact .pause a (ih t)
  | step f g _ ih => rw [Nat.add_right_comm]; exact .step f g (ih t)

theorem Chain.refines {b n p x q z k a} (h : Chain b n p x q z k a)
    (cert : PairedImage.accept b) : Guest.Resume.Trace .a n p x q z k := by
  induction h with
  | refl => exact .refl
  | step f g _ ih => exact .step f g ih
  | timer timer hit words _ ih =>
    have pause := (timer.refines cert hit words).2.2.2.2
    simpa only [Nat.zero_add] using append pause ih

/-- Erase timers from any prefix, preserving PC and exact retirement count.
If interrupts stop, the actual state can finish within the remaining bound. -/
theorem prefix_completion {b q x p y k a} (h : Input b .a q) (e : Entry b .a q x)
    (tr : Chain b q.code.length 0 x p y k a) :
    ∃ u w z d, XSteps guestProgram 0 x p u k ∧ Guest.Resume.ResumeAt .a q.code.length p u y ∧
      XSteps guestProgram p u stop w d ∧ Post b .a q x w (k+d) ∧
      XSteps guestProgram p y stop z d ∧ k+d ≤ 95 * q.code.length + 60 ∧
      reply z = (engine q.input q.code).elim .invalid Response.result := by
  obtain ⟨u,w,z,d,pre,same,tail,post,finish,_,answer⟩ :=
    Guest.Resume.simulation h e (tr.refines h.image)
  exact ⟨u,w,z,d,pre,same,tail,post,finish,post.bound,answer⟩

/-- A completed chain preserves its own payload (not all memory) and
agrees with both image prediction and the service on every loaded ISA run. -/
theorem every_return {b q x y k a} (h : Input b .a q) (e : Entry b .a q x)
    (tr : Chain b q.code.length 0 x stop y k a) :
    k ≤ 95 * q.code.length + 60 ∧ predict b .a = some (reply y) ∧
    reply y = (engine q.input q.code).elim .invalid Response.result ∧
    (∀ j, j < q.code.length → y.m.mem (Placement.dataPA .a + 24 + 8*j) = loadCode q.code j) ∧
    ∀ {p s t u c d}, Loaded q p s → Completed p s t u c d → reply y = receipt t := by
  obtain ⟨⟨w,_,post,same⟩,answer,pred,bound⟩ := Guest.Resume.every_return h e (tr.refines h.image)
  refine ⟨bound,pred,answer,?_,fun loaded run => answer.trans (contract loaded run).1.symm⟩
  intro j hj
  rw [← same.words j hj,post.mem,e.payload j hj,h.payload j hj]

/-- The same live-in relation works for either tenant. The two peer
histories need not match, and their scratch values can be unrelated. -/
theorem same_body {b b' t q x x' y y' k k'} (h : Input b t q) (h' : Input b' t q)
    (e : Entry b t q x) (e' : Entry b' t q x')
    (tr : Guest.Resume.Trace t q.code.length 0 x stop y k)
    (tr' : Guest.Resume.Trace t q.code.length 0 x' stop y' k') :
    reply y = reply y' ∧ k = k' := by
  have initial : Guest.Resume.ResumeAt t q.code.length 0 x x' := by
    refine ⟨⟨?_,by intro h; contradiction,by intro h; contradiction⟩,e'.hit,?_⟩
    · intro r hr
      change r ∈ [1,2,6,7,15] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact e.gas.trans e'.gas.symm
      · exact e.len.trans e'.len.symm
      · exact e.ptr.trans e'.ptr.symm
      · exact e.arg.trans e'.arg.symm
      · exact e.zero.trans e'.zero.symm
    · intro j hj
      rw [e.payload j hj,e'.payload j hj,h.payload j hj,h'.payload j hj]
  obtain ⟨⟨_,path,post,_⟩,ans,_⟩ := Guest.Resume.every_return h e tr
  obtain ⟨⟨_,path',_⟩,ans',_⟩ := Guest.Resume.every_return h e
    (.pause initial tr')
  exact ⟨ans.trans ans'.symm,(ret_det post.atRet path path').2⟩

/-- Two admitted images need only agree on the request. Even their initial
scratch registers, peer state, interrupt sites and pause counts can differ.
The count compares guest instructions, not elapsed time or handler work. -/
theorem isolation {b b' q x x' y y' k k' a a'} (h : Input b .a q) (h' : Input b' .a q)
    (e : Entry b .a q x) (e' : Entry b' .a q x')
    (tr : Chain b q.code.length 0 x stop y k a)
    (tr' : Chain b' q.code.length 0 x' stop y' k' a') :
    reply y = reply y' ∧ k = k' := by
  exact same_body h h' e e' (tr.refines h.image) (tr'.refines h'.image)

/-- Non-vacuity at any represented instruction boundary: a burst of any
finite size can actually take the timer gate and restore, with empty
supervisor intervals and unchanged user mapping. -/
theorem burst {b x u p} (cert : PairedImage.accept b) (start : AtPC u x p)
    (hit : Hit .a x.m) (n a : Nat) : ∃ y, Chain b n p x p y 0 a := by
  induction a generalizing u x with
  | zero => exact ⟨_,.refl⟩
  | succ a ih =>
    obtain ⟨r,irq,launch,gate,post⟩ := pause_trace cert start (fun _ => 0)
    obtain ⟨v,_,run,rip,_⟩ := post _ (.refl (save irq)) u
    have atNext : AtPC {v with cs := 0x23} (resume v x.m) p := by
      refine ⟨rip,rfl,start.2.2.1,rfl,?_,rfl,rfl⟩
      intro j hj
      have ne : j ≠ RSP := (by decide : ∀ r ∈ regs, r ≠ RSP) j hj
      exact (ite_eq_right ne).symm
    obtain ⟨y,tail⟩ := ih atNext hit
    exact ⟨y,.timer ⟨u,_,r,irq,_,u,start,launch,gate,.refl _,run⟩ hit (fun _ _ => rfl) tail⟩

private theorem finish {b n p x q y k a r z l} (tr : Chain b n p x q y k a)
    (run : XSteps guestProgram q y r z l) : Chain b n p x r z (k+l) a := by
  induction tr with
  | refl =>
    rw [Nat.zero_add]
    induction run with
    | refl => exact .refl
    | step f g _ ih => exact .step f g ih
  | step f g _ ih => rw [Nat.add_right_comm]; exact .step f g (ih run)
  | timer t hit words _ ih => exact .timer t hit words (ih run)

private theorem represent {p : Nat} (x : XSt) (hp : p < guestProgram.dropLast.length)
    (sp : Nat) (aligned : 8*sp = x.r RSP) (cf : x.cf = false) (zf : x.zf = false) :
    ∃ u, AtPC u x p := by
  refine ⟨⟨x.r,sp,address p,2,0x23,0x1b,0,0,fun _ => 0,0,0,0⟩,
    rfl,rfl,hp,aligned,fun _ _ => rfl,?_,?_⟩
  · exact (show decide (2 % 2 = 1) = false by decide).trans cf.symm
  · exact (show decide (2 / 64 % 2 = 1) = false by decide).trans zf.symm

/-- For every admitted request, arbitrary background memory and prescribed
number of timers there is a *completed* interrupted run from the ELF input. -/
theorem completed_burst {b q} (h : Input b .a q) (rest : Nat → Nat) (a : Nat) :
    ∃ y k, Chain b q.code.length 0 (input b .a rest) stop y k a ∧
      k ≤ 95 * q.code.length + 60 ∧ predict b .a = some (reply y) := by
  let x := input b .a rest
  obtain ⟨u,start⟩ := represent (p := 0) x (by decide +kernel)
    0x409f9 (by change 8 * 0x409f9 = Placement.sp - X86.KBASE - 48; decide +kernel) rfl rfl
  have e := ready h rest
  obtain ⟨y,tr⟩ := burst h.image start e.hit q.code.length a
  obtain ⟨_,_,z,d,_,_,_,_,run,_⟩ := prefix_completion h e tr
  have path := finish tr run
  have post := every_return h e path
  exact ⟨z,_,path,post.1,post.2.1⟩

end FormLang.Architecture.BootPauseChain
