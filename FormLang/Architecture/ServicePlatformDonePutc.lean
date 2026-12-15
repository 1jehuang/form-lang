import FormLang.Architecture.ServicePortLog
import FormLang.Architecture.ServiceFinish

namespace FormLang.Architecture.ServicePlatformDonePutc
open Backend.X64 Backend.X64.Dispatch BootSerialReturn
open ServicePortLog (writes)

variable {lsr : Nat → Nat}

private theorem sample (s : S) (hpc : s.pc = 0x101037) (dx : s.x.r 2 % 65536 = 0x3fd) (u : Uart s) :
    ∃ t, BootSerialReturn.Run lsr fixed s t 3 ∧ t.pc = (if thre (lsr s.reads) then 0x10103c else 0x101037) ∧
      Keep s.x t.x ∧ t.x.r 2 = s.x.r 2 ∧ Uart t ∧ t.reads = s.reads + 1 ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 0 / 256 = s.x.r 0 / 256 ∧ writes t.log = writes s.log ∧
      t.log = s.log ++ List.replicate 1 (.rd 0x3fd) := by
  refine ⟨_,.step (op := .inAlDx) (len := 1) (by rw [hpc]; decide)
    (.step (op := .testAl 32) (len := 2) ?_ (.step (op := .jz (-5)) (len := 2) ?_ (.refl _))),
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  · show fixed (s.pc+1) = _; rw [hpc]; decide
  · show fixed (s.pc+1+2) = _; rw [hpc]; decide
  · show (if _ then _ else _) = _
    simp only [BootSerialReturn.exec,hpc]
    by_cases h : thre (lsr s.reads)
    · have : ¬(al (setAl s.x (lsr s.reads)) &&& 32 = 0) := fun e => (thre_iff _ _).mp e h
      simp [this,h]
    · have : al (setAl s.x (lsr s.reads)) &&& 32 = 0 := (thre_iff _ _).mpr h
      simp [this,h,jump]
  · exact (keep_set _ _ (by decide) (by decide) (by decide)).trans (keep_flags _ _ _)
  · show (setAl s.x _).r 2 = _; simp [setAl]
  · intro e he
    simp only [BootSerialReturn.exec,List.mem_append,List.mem_singleton] at he
    rcases he with he | he
    · exact u e he
    · left; rw [he,dx]
  · change (s.x.r 0 / 256 * 256 + lsr s.reads % 256) / 256 = _
    omega
  · simp [BootSerialReturn.exec,writes]
  · simp [BootSerialReturn.exec,dx]

private theorem polling : ∀ k (s : S), s.pc = 0x101037 → s.x.r 2 % 65536 = 0x3fd → Uart s →
    (∀ j, j < k → ¬thre (lsr (s.reads+j))) → thre (lsr (s.reads+k)) →
    ∃ t, BootSerialReturn.Run lsr fixed s t (3*(k+1)) ∧ t.pc = 0x10103c ∧ Keep s.x t.x ∧ t.x.r 2 = s.x.r 2 ∧
      Uart t ∧ t.reads = s.reads + k + 1 ∧
      t.x.r 6 = s.x.r 6 ∧ t.x.r 0 / 256 = s.x.r 0 / 256 ∧ writes t.log = writes s.log ∧
      t.log = s.log ++ List.replicate (k+1) (.rd 0x3fd) := by
  intro k
  induction k with
  | zero =>
    intro s hpc dx u _ ok
    obtain ⟨t,r,pc,kp,d,ut,rd,si,ah,wr,events⟩ := sample (lsr := lsr) s hpc dx u
    rw [Nat.add_zero] at ok
    exact ⟨t,r,by rw [pc]; simp [ok],kp,d,ut,rd,si,ah,wr,events⟩
  | succ k ih =>
    intro s hpc dx u no ok
    obtain ⟨t,r,pc,kp,d,ut,rd,si,ah,wr,events⟩ := sample (lsr := lsr) s hpc dx u
    have miss := no 0 (by omega)
    rw [Nat.add_zero] at miss
    simp only [miss,ite_false] at pc
    obtain ⟨v,r',pc',kp',d',uv,rd',si',ah',wr',events'⟩ := ih t pc (by rw [d]; exact dx) ut
      (fun j hj => by rw [rd,Nat.add_assoc,Nat.add_comm 1]; exact no (j+1) (by omega))
      (by rw [rd,Nat.add_assoc,Nat.add_comm 1]; exact ok)
    refine ⟨v,?_,pc',kp.trans kp',d'.trans d,uv,by rw [rd',rd]; omega,
      si'.trans si,ah'.trans ah,wr'.trans wr,?_⟩
    · have := r.trans r'
      rwa [show 3 + 3*(k+1) = 3*(k+1+1) by omega] at this
    · rw [events',events,List.append_assoc]
      rfl


/-- Exact decoded putc cost in instructions, not hardware cycles. -/
theorem putc_ordered {B : Nat} {lsr : Nat → Nat} {s : S} (w : Within B lsr)
    (pc : s.pc = 0x101031) (u : Uart s) :
    ∃ t n, BootSerialReturn.Run lsr fixed s t n ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ Ret s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ Uart t ∧ ServiceFinish.poll lsr s.reads B = some t.reads ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (al s.x)] ∧ n + 3*s.reads = 6 + 3*t.reads ∧
      (ServicePlatformPortOrder.Ordered lsr s.reads s.log → ServicePlatformPortOrder.Ordered lsr t.reads t.log) := by
  let s1 := BootSerialReturn.exec lsr .movAhAl 2 s
  have r1 : BootSerialReturn.Run lsr fixed s s1 1 := .step (by rw [pc]; decide) (.refl _)
  have k1 : Keep s.x s1.x := keep_set _ _ (by decide) (by decide) (by decide)
  have p1 : s1.pc = 0x101033 := congrArg (· + 2) pc
  let s2 := BootSerialReturn.exec lsr (.movDx 0x3fd) 4 s1
  have r2 : BootSerialReturn.Run lsr fixed s1 s2 1 := .step (by rw [p1]; decide) (.refl _)
  have k2 : Keep s1.x s2.x := keep_set _ _ (by decide) (by decide) (by decide)
  have dx : s2.x.r 2 % 65536 = 0x3fd := by simp [s2,BootSerialReturn.exec]
  have p2 : s2.pc = 0x101037 := by simp [s2,BootSerialReturn.exec,p1]
  have u2 : Uart s2 := u
  obtain ⟨k,kB,ok⟩ := w s2.reads
  obtain ⟨m,mk,pm,lt⟩ := least (P := fun n => thre (lsr (s2.reads+n))) k ⟨k,Nat.le_refl _,ok⟩
  obtain ⟨s3,r3,p3,k3,_,u3,rd,si,ah,wr,events⟩ := polling m s2 p2 dx u2 lt pm
  let s4 := BootSerialReturn.exec lsr .movAlAh 2 s3
  have r4 : BootSerialReturn.Run lsr fixed s3 s4 1 := .step (by rw [p3]; decide) (.refl _)
  have k4 : Keep s3.x s4.x := keep_set _ _ (by decide) (by decide) (by decide)
  have p4 : s4.pc = 0x10103e := congrArg (· + 2) p3
  let s5 := BootSerialReturn.exec lsr (.movDx 0x3f8) 4 s4
  have r5 : BootSerialReturn.Run lsr fixed s4 s5 1 := .step (by rw [p4]; decide) (.refl _)
  have k5 : Keep s4.x s5.x := keep_set _ _ (by decide) (by decide) (by decide)
  have dx5 : s5.x.r 2 % 65536 = 0x3f8 := by simp [s5,BootSerialReturn.exec]
  have p5 : s5.pc = 0x101042 := by simp [s5,BootSerialReturn.exec,p4]
  let s6 := BootSerialReturn.exec lsr .outDxAl 1 s5
  have r6 : BootSerialReturn.Run lsr fixed s5 s6 1 := .step (by rw [p5]; decide) (.refl _)
  have u6 : Uart s6 := by
    intro e he
    simp only [s6,BootSerialReturn.exec,List.mem_append,List.mem_singleton] at he
    rcases he with he | he
    · exact u3 e he
    · right; exact ⟨_,by rw [he,dx5]⟩
  have p6 : s6.pc = 0x101043 := by simp [s6,BootSerialReturn.exec,p5]
  let s7 := BootSerialReturn.exec lsr .ret 1 s6
  have r7 : BootSerialReturn.Run lsr fixed s6 s7 1 := .step (by rw [p6]; decide) (.refl _)
  have kk : Keep s.x s6.x := k1.trans (k2.trans (k3.trans (k4.trans k5)))
  refine ⟨s7,_,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))),?_,?_,si,u6,?_,?_,?_,?_⟩
  · show s6.x.m.mem (s6.x.r RSP) = _; rw [kk.mem,kk.sp]
  · have e : s7.x = s6.x.set RSP (s6.x.r RSP + 8) := rfl
    rw [e]
    exact ⟨kk.mem,kk.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,kk.df,by simp [RSP,kk.job],by simp [RSP,kk.rcx],by simp [kk.sp]⟩
  · exact ServiceFinish.poll_some_iff.mpr ⟨m,Nat.lt_of_le_of_lt mk kB,rd,pm,lt⟩
  · have val : al s5.x = al s.x := by
      change al (setAl s3.x (s3.x.r 0 / 256 % 256)) = _
      rw [al_setAl,ah]
      change (s.x.r 0 / 65536 * 65536 + al s.x * 256 + al s.x) / 256 % 256 % 256 = _
      have small : al s.x < 256 := Nat.mod_lt _ (by decide)
      generalize s.x.r 0 / 65536 = q
      rw [show (q * 65536 + al s.x * 256 + al s.x) / 256 = q * 256 + al s.x by omega]
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small]
    change writes (s3.log ++ [.wr (s5.x.r 2 % 65536) (al s5.x)]) = _
    change writes s3.log = writes s.log at wr
    rw [dx5,val,← wr]; simp [writes]
  · change _ + 3*s2.reads = 6 + 3*s3.reads
    rw [rd]; omega
  · intro h
    refine ServicePlatformPortOrder.advance (s := s) (t := s7) (v := al s5.x) h
      ⟨m,rd,pm,lt⟩ (Nat.mod_lt _ (by decide)) ?_
    change s3.log ++ [.wr (s5.x.r 2 % 65536) (al s5.x)] =
      s2.log ++ List.replicate (s3.reads - s2.reads) (.rd 0x3fd) ++ [.wr 0x3f8 (al s5.x)]
    rw [dx5,events,show s3.reads - s2.reads = m+1 by omega]

/-- Exact decoded putc cost in instructions, not hardware cycles. -/
theorem putc {B : Nat} {lsr : Nat → Nat} {s : S} (w : Within B lsr)
    (pc : s.pc = 0x101031) (u : Uart s) :
    ∃ t n, BootSerialReturn.Run lsr fixed s t n ∧ t.pc = s.x.m.mem (s.x.r RSP) ∧ Ret s.x t.x ∧
      t.x.r 6 = s.x.r 6 ∧ Uart t ∧ ServiceFinish.poll lsr s.reads B = some t.reads ∧
      writes t.log = writes s.log ++ [UInt8.ofNat (al s.x)] ∧ n + 3*s.reads = 6 + 3*t.reads := by
  obtain ⟨t,n,r,p,k,si,ut,poll,wr,cost,_⟩ := putc_ordered w pc u
  exact ⟨t,n,r,p,k,si,ut,poll,wr,cost⟩

#print axioms putc_ordered
#print axioms putc

end FormLang.Architecture.ServicePlatformDonePutc
