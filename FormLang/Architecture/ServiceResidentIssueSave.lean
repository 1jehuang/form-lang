import FormLang.Architecture.ServiceResidentIssueRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

private theorem spillText {mem a v} (t : Text mem) (h : a < 0x11e000) :
    Text (X86.upd mem a v) := by
  have keep (p n : Nat) (hp : 0x11e000 ≤ p) :
      ServiceLoader.block (Prime.image (X86.upd mem a v)) p n =
      ServiceLoader.block (Prime.image mem) p n := by
    unfold ServiceLoader.block
    apply congrArg (List.ofFn (n := n))
    funext j
    have ne : p+j.val-(p+j.val)%8 ≠ a := by omega
    simp only [Prime.image,X86.upd,ite_eq_right ne]
  exact ⟨(keep 0x11e63a 145 (by decide)).trans t.reader, (keep 0x11e805 5 (by decide)).trans t.reject,
    (keep 0x11e9b8 7 (by decide)).trans t.low, (keep 0x11eb51 19 (by decide)).trans t.cancel⟩

theorem save {x : XSt} {i m : Nat} (t : Text x.m.mem) (hi : i < 16)
    (sp : x.r RSP = 0x11af90) (r9 : x.r 9 = 0) (dx : x.r 2 = i)
    (cx : x.r 1 = data i) (si : x.r 6 = 1) (r8 : x.r 8 = m) (small : m ≤ 1) :
    ∃ y : XSt, Trail i 7 (entry x) ⟨0x11e651,y⟩ ∧
      y.m.mem = X86.upd (X86.upd x.m.mem 0x11af98 0) 0x11afa0 i ∧
      y.r 6 = data i ∧ y.r 7 = 0 ∧ y.r 2 = 0 ∧ y.r 8 = 1 ∧ y.r 9 = m := by
  let a := put x (stack x 8) (x.r 9)
  let b := a.set 7 0
  let c := b.set 9 (b.r 8 % 2^32)
  let d := c.set 8 (c.r 6 % 2^32)
  let e := put d (stack d 16) (d.r 2)
  let f := e.set 6 (e.r 1)
  have p : stack x 8 = 0x11af98 := by unfold stack; rw [sp]
  have q : stack d 16 = 0x11afa0 := by
    change (x.r RSP + 16) % 2^64 = _
    rw [sp]
  have ma : a.m.mem = X86.upd x.m.mem 0x11af98 0 := by
    change X86.upd x.m.mem (stack x 8) (x.r 9 % 2^64) = _
    rw [p,r9]
  have me : e.m.mem = X86.upd a.m.mem 0x11afa0 i := by
    change X86.upd a.m.mem (stack d 16) (x.r 2 % 2^64) = _
    rw [q,dx,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have ta : Text a.m.mem := by rw [ma]; exact spillText t (by decide)
  have te : Text e.m.mem := by rw [me]; exact spillText ta (by decide)
  refine ⟨f.set 2 0,?_,me.trans (by rw [ma]),cx,rfl,rfl,?_,?_⟩
  · have s1 : Trail i 1 ⟨0x11e63a,x⟩ ⟨0x11e63f,a⟩ :=
      Issue.fire (i := i) (x := x) (at_11e63a t) (by decide) p
    have s2 : Trail i 1 ⟨0x11e63f,a⟩ ⟨0x11e641,b⟩ :=
      Issue.fire (i := i) (x := a) (at_11e63f ta) (by decide) trivial
    have s3 : Trail i 1 ⟨0x11e641,b⟩ ⟨0x11e644,c⟩ :=
      Issue.fire (i := i) (x := b) (at_11e641 ta) (by decide) trivial
    have s4 : Trail i 1 ⟨0x11e644,c⟩ ⟨0x11e647,d⟩ :=
      Issue.fire (i := i) (x := c) (at_11e644 ta) (by decide) trivial
    have s5 : Trail i 1 ⟨0x11e647,d⟩ ⟨0x11e64c,e⟩ :=
      Issue.fire (i := i) (x := d) (at_11e647 ta) (by decide) q
    have s6 : Trail i 1 ⟨0x11e64c,e⟩ ⟨0x11e64f,f⟩ :=
      Issue.fire (i := i) (x := e) (at_11e64c te) (by decide) trivial
    have s7 : Trail i 1 ⟨0x11e64f,f⟩ ⟨0x11e651,f.set 2 0⟩ :=
      Issue.fire (i := i) (x := f) (at_11e64f te) (by decide) trivial
    exact (((((s1.join s2).join s3).join s4).join s5).join s6).join s7
  · change x.r 6 % 2^32 = 1
    rw [si]
  · change x.r 8 % 2^32 = m
    rw [r8,Nat.mod_eq_of_lt (show m < 2^32 by omega)]

#print axioms save

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
