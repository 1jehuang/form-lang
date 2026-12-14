import FormLang.Architecture.ServiceOutcome
import FormLang.Architecture.ServicePortLog

/-! Terminal service path at the console boundary. Fetch the DONE message
from the linked program and poll for each byte, beginning after the last
row's final status read. The exit device maps value n to 2*n+1. This is
an I/O model, not x86 execution of the console loop or a device proof. -/
namespace FormLang.Architecture.ServiceFinish
open Backend.X64 BootSerialReturn ServiceCertificate ServiceRun ServicePortLog

/-- Consume the first ready sample, never the whole bound if ready early. -/
def poll (lsr : Nat → Nat) (n : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => if lsr n % 256 &&& 32 = 0 then poll lsr (n+1) fuel else some (n+1)

section
variable {lsr : Nat → Nat} {n B j : Nat}

private theorem missed_succ :
    (∀ k < B+1, ¬ thre (lsr (n+k))) ↔
      ¬ thre (lsr n) ∧ ∀ k < B, ¬ thre (lsr (n+1+k)) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun k hk => ?_⟩
    rw [show n+1+k = n+k.succ by omega]
    exact h _ (by omega)
  · rintro ⟨head,tail⟩ (_ | k) hk
    · exact head
    · rw [show n+k.succ = n+1+k by omega]
      exact tail k (by omega)

theorem poll_none_iff : poll lsr n B = none ↔ ∀ k < B, ¬ thre (lsr (n+k)) := by
  induction B generalizing n with
  | zero => simp [poll]
  | succ B ih =>
    rw [poll, missed_succ]
    split <;> simp_all [thre]

/-- The returned cursor is one past the first ready sample in the budget. -/
theorem poll_some_iff : poll lsr n B = some j ↔
    ∃ k < B, j = n+k+1 ∧ thre (lsr (n+k)) ∧ ∀ i < k, ¬ thre (lsr (n+i)) := by
  induction B generalizing n with
  | zero => simp [poll]
  | succ B ih =>
    rw [poll]; split
    · rename_i busy
      have miss : ¬ thre (lsr n) := fun h => h busy
      rw [ih]
      constructor
      · rintro ⟨k,hk,eq,hit,prev⟩
        refine ⟨k+1, by omega, by omega, ?_, missed_succ.mpr ⟨miss,prev⟩⟩
        rwa [show n+(k+1) = n+1+k by omega]
      · rintro ⟨_ | k,hk,eq,hit,prev⟩
        · exact (miss hit).elim
        · refine ⟨k, by omega, by omega, ?_, (missed_succ.mp prev).2⟩
          rwa [show n+1+k = n+k.succ by omega]
    · rename_i hit
      constructor
      · intro eq
        exact ⟨0, by omega, (Option.some.inj eq).symm, hit, by simp⟩
      · rintro ⟨k,_,eq,_,prev⟩
        cases k with
        | zero => exact congrArg some eq.symm
        | succ k => exact (prev 0 (by omega) hit).elim

end

theorem ready {lsr : Nat → Nat} {n k B : Nat} (small : k < B) (hit : thre (lsr (n+k))) :
    ∃ j, poll lsr n B = some j ∧ n < j ∧ j ≤ n+B := by
  induction B generalizing k n with
  | zero => omega
  | succ B ih =>
    rw [poll]; split
    · rename_i busy
      cases k with
      | zero => exact False.elim (hit busy)
      | succ k =>
        rw [show n + k.succ = n+1+k by omega] at hit
        obtain ⟨j,h,lo,hi⟩ := ih (by omega : k < B) hit
        exact ⟨j,h,by omega,by omega⟩
    · exact ⟨_,rfl,by omega,by omega⟩

/-- NUL ends the message without a final UART write. A missing terminator
or an exhausted polling budget is not a successful completion. -/
def send (lsr : Nat → Nat) (B : Nat) : Nat → Receipt.Bytes → Option (Receipt.Bytes × Nat)
  | _, [] => none
  | n, b::bs => do
    if b = 0 then return ([],n)
    let next ← poll lsr n B
    let (tail,last) ← send lsr B next bs
    return (b::tail,last)

variable {lsr : Nat → Nat} {B : Nat}

theorem sent (w : Within B lsr) (n : Nat) (bs : Receipt.Bytes) (nz : 0 ∉ bs) :
    ∃ j, send lsr B n (bs ++ [0]) = some (bs,j) ∧ j ≤ n + bs.length*B := by
  induction bs generalizing n with
  | nil => exact ⟨n,by simp [send],by simp⟩
  | cons b bs ih =>
    simp only [List.mem_cons,not_or] at nz
    obtain ⟨k,small,hit⟩ := w n
    obtain ⟨p,read,_,bound⟩ := ready small hit
    obtain ⟨j,tail,le⟩ := ih p nz.2
    exact ⟨j,by simp [send,Ne.symm nz.1,read,tail],by rw [List.length_cons,Nat.succ_mul]; omega⟩

/-- MOV EBX,imm32 at DONE, and OUT EAX,0xf4 followed by HLT. Check the
whole linked block before using its exit immediate. -/
def status (b : ByteArray) : Option Nat := do
  let block := (b.extract 0x2044 (0x2044 + Receipt.finishBytes.length)).data.toList
  guard (block = Receipt.finishBytes)
  let low ← block[6]?
  return 2*low.toNat+1

theorem status_eq {b} (cert : Receipt.accept b) : status b = some 33 := by
  have mem : (0x2044,Receipt.finishBytes) ∈ Receipt.spans := by
    unfold Receipt.spans; iterate 9 apply List.Mem.tail
    exact .head _
  rw [status,Receipt.linked cert mem,List.toList_toArray]; rfl

/-- Consume the actual reload branch. The two row logs are not predictions. -/
def observe {b} (p : Pair b B lsr) : Option (Receipt.Bytes × Nat × Nat) := do
  guard (BootCallSite.nextPC BootCallSite.service p.d.z = 0x101044)
  let code ← Receipt.program b
  let (suffix,j) ← send lsr B (p.a.t.reads + p.d.t.reads) code.done
  let result ← status b
  return (writes p.a.t.log ++ writes p.d.t.log ++ suffix, result, j)

/-- Each transmitted byte consumes exactly one successful poll. No readiness
assumption is needed: a failed poll anywhere suppresses the complete result. -/
private theorem send_exact (bs : Receipt.Bytes) (nz : 0 ∉ bs) (n : Nat) :
    send lsr B n (bs ++ [0]) =
      ((List.range bs.length).foldlM (fun j _ => poll lsr j B) n).map (fun j => (bs,j)) := by
  induction bs generalizing n with
  | nil => simp [send]
  | cons b bs ih =>
    simp only [List.mem_cons,not_or] at nz
    rw [List.cons_append, send, List.length_cons, List.range_succ_eq_map, List.foldlM_cons]
    simp only [Ne.symm nz.1, ↓reduceIte, List.foldlM_map, ih nz.2]
    cases poll lsr n B with
    | none => rfl
    | some j =>
      simp only [Option.bind_some, Option.bind_eq_bind]
      cases (List.range bs.length).foldlM (fun k _ => poll lsr k B) j <;> rfl

/-- Given completed rows, DONE either times out or returns precisely the
checked wire and debug status. This does not exclude partial device writes. -/
theorem observe_exact {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Guest.Exit.check b) (p : Pair b B lsr) :
    observe p = ((List.range 15).foldlM (fun j _ => poll lsr j B)
      (p.a.t.reads + p.d.t.reads)).map (fun j => (uart,33,j)) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  have term := (terminal ok p).2.1
  change BootCallSite.nextPC BootCallSite.service p.d.z = 0x101044 at term
  have done : Receipt.expected.done = Receipt.banner true ++ [0] := rfl
  have len : (Receipt.banner true).length = 15 := rfl
  simp only [observe,guard,term,↓reduceIte,Receipt.decoded cert,Option.bind_eq_bind,Option.bind_some,done,
    send_exact _ (by decide : 0 ∉ Receipt.banner true),len,status_eq cert]
  cases (List.range 15).foldlM (fun j _ => poll lsr j B) (p.a.t.reads + p.d.t.reads) <;>
    simp [ServicePortLog.paired ok exit p,-List.append_assoc]

private theorem timeout_iff (xs : List Nat) (n : Nat) :
    xs.foldlM (fun j _ => poll lsr j B) n = none ↔
      ∃ pre x post j, xs = pre ++ x :: post ∧
        pre.foldlM (fun k _ => poll lsr k B) n = some j ∧
        ∀ k < B, ¬ thre (lsr (j+k)) := by
  constructor
  · induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldlM_cons]
      cases e : poll lsr n B with
      | none => exact fun _ => ⟨[],x,xs,n,rfl,rfl,poll_none_iff.mp e⟩
      | some m =>
        intro h
        obtain ⟨pre,y,post,j,rfl,run,busy⟩ := (ih m) h
        exact ⟨x::pre,y,post,j,rfl,by rw [List.foldlM_cons,e]; exact run,busy⟩
  · rintro ⟨pre,x,post,j,rfl,run,busy⟩
    rw [List.foldlM_append,run,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,
      poll_none_iff.mpr busy]
    rfl

/-- A missing observation after completed rows is exactly a full busy window
at a reachable DONE byte. A busy window elsewhere is irrelevant. -/
theorem observe_none_iff {b uart} (ok : ServiceCapstone.check b = some uart)
    (exit : Guest.Exit.check b) (p : Pair b B lsr) :
    observe p = none ↔ ∃ pre x post j, List.range 15 = pre ++ x :: post ∧
      pre.foldlM (fun k _ => poll lsr k B) (p.a.t.reads + p.d.t.reads) = some j ∧
      ∀ k < B, ¬ thre (lsr (j+k)) := by
  rw [observe_exact ok exit,Option.map_eq_none_iff,timeout_iff]

theorem result {b uart} (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (w : Within B lsr) (p : Pair b B lsr) :
    ∃ j, observe p = some (uart,33,j) ∧ j ≤ p.a.t.reads + p.d.t.reads + 15*B ∧
      Receipt.readPair uart = some (answer b .a,some 255) ∧
      released b 33 uart = some (answer b .a,some 255) := by
  obtain ⟨wire,probe,_⟩ := ServiceCapstone.accepted ok
  obtain ⟨valid,_,eq⟩ := ServicePolicy.admission_iff.mp wire
  have cert := (gate valid).2
  have term := (terminal ok p).2.1
  change BootCallSite.nextPC BootCallSite.service p.d.z = 0x101044 at term
  obtain ⟨j,out,bound⟩ := sent w (p.a.t.reads + p.d.t.reads) (Receipt.banner true) (by decide)
  have sentDone : send lsr B (p.a.t.reads + p.d.t.reads) Receipt.expected.done = some (Receipt.banner true,j) := out
  refine ⟨j,?_,bound,?_,(outcome ok exit p).release⟩
  · simp [observe,guard,term,Receipt.decoded cert,sentDone,status_eq cert,-List.append_assoc,
      ServicePortLog.paired ok exit p]
  · rw [eq,ServicePolicy.peer_reply valid probe,Receipt.paired]

end FormLang.Architecture.ServiceFinish
