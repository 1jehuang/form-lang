import FormLang.Architecture.ServiceResidentNonceWalk
import FormLang.Architecture.ServiceResidentNonceWord
import FormLang.Architecture.ServiceResidentNonceGuard
import FormLang.Architecture.ServiceResidentNonceCuts
import FormLang.Architecture.ServiceResidentHelloWalk

/-! A single linked RX execution. Unread planned bytes need not match the
input tape. Only completed MOVs may contribute to the comparison. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked ServiceResident.Raw Sys.KResident
open ServicePilotWirePoll (Status)

def cost (st : Status) (i j : Nat) (ok : Bool) (c n : Nat) :=
  1 + bill st i j ok c + if ok then (if n = 0 then 4 else 2) else 0

structure Result (x : XSt) (u : Hello.S) (st d : Status) (i j : Nat) (ok : Bool)
    (c n : Nat) (v : S) : Prop where
  steps : run st d (cost st i j ok c n) (start x u) = some v
  taken : (putLE 8 n).take c = window d 0 c
  base : v.base = write x 0x11b408 ((putLE 8 n).take c)
  count : v.reads = j ∧ v.rx = c ∧ v.sent = Hello.bytes
  size : if ok then c = 8 else c < 8
  full : ok = true → v.base.m.mem 0x11b408 % 2^64 = n
  next : ok = true → n ≠ 0 → v.pc = 0x11e265 ∧ v.sp = 0x11b018 ∧ v.di = 0x11b410
  back : ok = false ∨ n = 0 → v.pc = 0x1003da ∧ v.sp = 0x11b020 ∧ v.ax = 0

variable {x : XSt} {st d : Status} {i j : Nat} {u : Hello.S}

private theorem enter_rx (t : Text x.m.mem) (st d : Status) (g : Hello.Ends i true u) :
    run st d 1 (start x u) = some (beginAt x 0 i u.ax u.cx u.dx u.zf) := by
  obtain ⟨pc,sp,_,_,sent⟩ := g.accepted rfl
  refine fire (at_11e21d t) pc (by decide) rfl ?_
  simp only [run,act,start,beginAt,pc,sp,g.count,sent]

private theorem finish (t : Text x.m.mem) (st d : Status) (j ax k n : Nat)
    (read : x.m.mem 0x11b408 % 2^64 = n) :
    ∃ v, run st d (if n = 0 then 4 else 2) (land x 8 j true k ax) = some v ∧
      v.base = x ∧ v.reads = j ∧ v.rx = 8 ∧ v.sent = Hello.bytes ∧
      (n ≠ 0 → v.pc = 0x11e265 ∧ v.sp = 0x11b018 ∧ v.di = 0x11b410) ∧
      (n = 0 → v.pc = 0x1003da ∧ v.sp = 0x11b020 ∧ v.ax = 0) := by
  refine ⟨_,guard t st d j ax k n read,?_⟩
  cases n <;> simp [checked]

theorem execute {n : Nat} {ok : Bool} {ys : List Traffic.Op} (t : Text x.m.mem)
    (g : Hello.Ends i true u) (fit : n < 2^64)
    (p : Traffic.Walk st i (Traffic.receive (putLE 8 n)) j ok ys) (src : Follows d 0 ys) :
    ∃ v, Result x u st d i j ok ys.length n v := by
  obtain ⟨size,_,taken⟩ := input p src
  rw [putLE_length] at size
  obtain ⟨k,ax,body⟩ := walk t [] _ u.ax u.cx u.dx u.zf (by simp [putLE_length])
    (by intro h; have l := putLE_length 8 n; rw [h] at l; contradiction) p
    (by simpa using taken)
  simp only [write,List.nil_append,List.length_nil,Nat.zero_add] at body
  have path := join (enter_rx t st d g) body
  cases ok
  · exact ⟨_,path,taken,rfl,⟨rfl,rfl,rfl⟩,size,by simp,by simp,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · have full : ys.length = 8 := size
    have all : (putLE 8 n).take ys.length = putLE 8 n := by
      apply List.take_of_length_le; simp [putLE_length,full]
    have read := word x n fit
    have keep := t.written (x := x) (bs := putLE 8 n) (by simp [putLE_length])
    obtain ⟨v,tail,mem,rx,c,tx,accept,reject⟩ := finish keep st d j ax k n read
    rw [all,full] at path
    refine ⟨v,?_,taken,?_,⟨rx,c.trans full.symm,tx⟩,size,?_,fun _ => accept,?_⟩
    · rw [full]; exact join path tail
    · rw [all]; exact mem
    · intro; rw [mem]; exact read
    · exact fun bad => reject (bad.resolve_left (by decide))

#print axioms execute
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
