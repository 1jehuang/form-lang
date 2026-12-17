import FormLang.Stage2.HostPortPrintBytes

/-! Execute the three-instruction `LODSQ; STOSB; LOOP` cycle. The unread
suffix still resides in the original translated host words. The growing
prefix is described by precise STOSB physical byte destinations. RCX, not
an assumed loop trip count, determines the final fall-through. -/
namespace FormLang.Stage2.HostPort.Print
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify hostBase hostWords)
open CheckedIO (fetched advance)
open SimdGuest.Host (lower)
open Hardware MemoryAccess

structure Cursor (w : Window) (x : State) (ev : Event) (a : Nat) (data : List Nat)
    (i : Nat) (u : State) : Prop extends Saved x ev.command data.length u where
  written : Filled w data i x.mem u.mem
  source : (u.reg .rsi).toNat = lower (a+i)
  dest : (u.reg .rdi).toNat = buffer w data.length+i
  remaining : (u.reg .rcx).toNat = data.length-i

variable {bs : Bytes} {w : Window} {ev : Event} {x u : State} {a ip i : Nat} {data : List Nat}

private theorem first (req : Request bs w ev ip x) (bound : Bounds a data)
    (start : Opened bs w x ev a data.length) (deep : Deep w data.length) :
    Cursor w x ev a data 0 (allocated x ev a data.length) := by
  refine ⟨start.saved,⟨Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩,?_,
    start.saved.address deep req.sp bound.cap,start.loaded.count⟩
  have addr := bound.start
  exact Nat.mod_eq_of_lt (show lower a < 2^64 by unfold lower hostBase; unfold hostWords at addr; omega)

private theorem Cursor.read (cur : Cursor w x ev a data i u) (req : Request bs w ev ip x)
    (pkt : Packet a data ev) (bound : Bounds a data) (deep : Deep w data.length) (hi : i < data.length) :
    MemoryAccess.load w.env u.mem (u.reg .rsi).toNat 8 = .ok data[i] := by
  have limit := bound.limit
  have inside : a+i < hostWords := by omega
  have seen := (cur.written.mapped deep req.ram) (a+i) inside
  rw [cur.source,MemoryAccess.load,fullRead w inside,← pkt.dataAt i hi,← seen]; rfl

private def lods (u : State) (b : Nat) := (u.set .rax (UInt64.ofNat b)).set .rsi (u.reg .rsi+8)

private def stos (w : Window) (u : State) (n i b : Nat) : State :=
  {(lods u b).set .rdi (u.reg .rdi+1) with mem := put w n i u.mem b}

private def step (w : Window) (u : State) (n i b : Nat) : State :=
  (stos w u n i b).set .rcx (u.reg .rcx-1)

private theorem Cursor.dec (cur : Cursor w x ev a data i u) (hi : i < data.length) :
    (u.reg .rcx-1).toNat = data.length-(i+1) := by
  have rem := cur.remaining
  have le : (1 : UInt64) ≤ u.reg .rcx := by change 1 ≤ (u.reg .rcx).toNat; omega
  rw [UInt64.toNat_sub_of_le _ _ le,rem]
  change data.length-i-1 = _; omega

private theorem Cursor.next (cur : Cursor w x ev a data i u) (deep : Deep w data.length)
    (bound : Bounds a data) (hi : i < data.length) :
    Cursor w x ev a data (i+1) (step w u data.length i data[i]) := by
  have octet := bound.bytes data[i] (List.getElem_mem _)
  refine ⟨⟨?_,cur.r9,cur.r10,cur.code,cur.length,cur.sp,cur.df⟩,
    cur.written.next deep hi octet,?_,?_,cur.dec hi⟩
  · intro q live
    refine Eq.trans ?_ (cur.keep q live)
    rcases live with rfl | rfl | rfl | rfl | rfl <;> rfl
  · change (u.reg .rsi + 8).toNat = _
    rw [UInt64.toNat_add,cur.source]
    change (lower (a+i) + 8)%2^64 = _
    have limit := bound.limit
    unfold lower hostBase; unfold hostWords at limit
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · change (u.reg .rdi + 1).toNat = _
    rw [UInt64.toNat_add,cur.dest]
    change (buffer w data.length+i+1)%2^64 = _
    have limit := inside deep hi
    have top := w.canonical
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem Cursor.cycle (cur : Cursor w x ev a data i u) (ok : verify bs = true)
    (req : Request bs w ev ip x) (pkt : Packet a data ev) (bound : Bounds a data)
    (deep : Deep w data.length) (hi : i < data.length) :
    CheckedIO.Steps bs w.env 0x289 u (if i+1 = data.length then 0x28e else 0x289)
      (step w u data.length i data[i]) 3 := by
  let b := data[i]
  let v := lods u b
  let z := stos w u data.length i b
  let y := step w u data.length i b
  refine .step (op := .basic (.lods 8)) (len := 2) (next := 0x28b) (y := v)
    (fetched ok rfl) ?_ ?_
  · change (MemoryAccess.load w.env u.mem (u.reg .rsi).toNat 8).toOption.bind
      (fun j => some (0x28b,(u.set .rax (UInt64.ofNat j)).set .rsi (advance u .rsi 8))) = _
    rw [cur.read req pkt bound deep hi,advance,cur.df]; rfl
  refine .step (op := .basic (.stos 1)) (len := 1) (next := 0x28c) (y := z)
    (fetched ok rfl) ?_ ?_
  · have small : (UInt64.ofNat b).toNat = b := by
      have octet : b < 256 := bound.bytes data[i] (List.getElem_mem _)
      exact Nat.mod_eq_of_lt (by omega)
    change (MemoryAccess.store w.env u.mem (u.reg .rdi).toNat 1 (UInt64.ofNat b).toNat).toOption.bind
      (fun m => some (0x28c,{v.set .rdi (advance v .rdi 1) with mem := m})) = _
    rw [cur.dest,small,store_byte _ deep hi,advance,show v.df = false from cur.df]; rfl
  refine .step (op := .basic (.loop (-5))) (len := 2) (fetched ok rfl) ?_ .refl
  have flag : (u.reg .rcx-1 == 0) = decide (i+1 = data.length) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← UInt64.toNat_inj,cur.dec hi]
    change data.length-(i+1) = 0 ↔ _; omega
  change (if u.reg .rcx-1 == 0 then some (0x28e,y) else LinuxExec.jump 0x28e (-5) y) = _
  rw [flag]
  by_cases last : i+1 = data.length
  · rw [ite_eq_left last,decide_eq_true last]; rfl
  · rw [ite_eq_right last,decide_eq_false last]; rfl

private theorem Cursor.finish (cur : Cursor w x ev a data i u) (ok : verify bs = true)
    (req : Request bs w ev ip x) (pkt : Packet a data ev) (bound : Bounds a data)
    (deep : Deep w data.length) :
    ∃ z, CheckedIO.Steps bs w.env (if i = data.length then 0x28e else 0x289) u 0x28e z
      ((data.length-i)*3) ∧ Cursor w x ev a data data.length z := by
  generalize rem : data.length-i = n
  induction n generalizing u i with
  | zero =>
    have le := cur.written.progress
    have done : i = data.length := by omega
    subst i
    rw [ite_eq_left rfl]
    exact ⟨u,.refl,cur⟩
  | succ n ih =>
    have hi : i < data.length := by omega
    have step := cur.cycle ok req pkt bound deep hi
    obtain ⟨z,rest,post⟩ := ih (cur.next deep bound hi) (by omega)
    rw [ite_eq_right (Nat.ne_of_lt hi),show (n+1)*3 = 3+n*3 by omega]
    exact ⟨z,step.trans rest,post⟩

/-- Exactly three successful instructions per byte, even for a one-byte
buffer. No premise about the initial contents of the scratch region. -/
theorem copy (req : Request bs w ev ip x) (ok : verify bs = true) (pkt : Packet a data ev)
    (bound : Bounds a data) (deep : Deep w data.length) (start : Opened bs w x ev a data.length) :
    ∃ z, CheckedIO.Steps bs w.env 0x289 (allocated x ev a data.length) 0x28e z
      (data.length*3) ∧ Cursor w x ev a data data.length z := by
  have loop := (first req bound start deep).finish ok req pkt bound deep
  rwa [ite_eq_right (Nat.ne_of_lt bound.positive),Nat.sub_zero] at loop

end FormLang.Stage2.HostPort.Print
