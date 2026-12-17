import FormLang.Stage2.HostPortPrintLoad

/-! Count, start and end guards. Only after the first two comparisons is
the indexed addition known not to wrap. JAE rejects a start equal to
`hostWords`, while JA accepts a one-past end at that very limit. -/
namespace FormLang.Stage2.HostPort.Print
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (verify hostWords)
open CheckedIO (fetched cmp)

variable {bs : Bytes} {w : Window} {x : State} {ip a n : Nat} {ev : Event} {data : List Nat}

private theorem start_guard (ok : verify bs = true) (w : Window)
    (source : (x.reg .rsi).toNat = a) (limit : (x.reg .r14).toNat = hostWords) :
    CheckedIO.Steps bs w.env 0x25f x (if a < hostWords then 0x268 else 0x16d)
      (cmp x a hostWords) 2 := by
  let y := cmp x a hostWords
  refine .step (op := .basic (.cmpR 6 14)) (len := 3) (next := 0x262) (y := y)
    (fetched ok rfl) ?_ ?_
  · change some (0x262,cmp x (x.reg .rsi).toNat (x.reg .r14).toNat) = _
    rw [source,limit]
  refine .step (op := .basic (.jcc .aboveEq (-251))) (len := 6) (fetched ok rfl) ?_ .refl
  change (if !decide (a < hostWords) then LinuxExec.jump 0x268 (-251) y else some (0x268,y)) = _
  by_cases h : a < hostWords
  · rw [ite_eq_left h,decide_eq_true h]; rfl
  · rw [ite_eq_right h,decide_eq_false h]; rfl

def checked (x : State) (a n : Nat) : State :=
  cmp (x.set .rax (UInt64.ofNat (a+n))) (a+n) hostWords

private theorem end_guard (ok : verify bs = true) (w : Window)
    (src : (x.reg .rsi).toNat = a) (count : (x.reg .rcx).toNat = n)
    (limit : (x.reg .r14).toNat = hostWords) (start : a < hostWords) (cap : n ≤ 0x20000) :
    CheckedIO.Steps bs w.env 0x268 x (if a+n ≤ hostWords then 0x275 else 0x16d)
      (checked x a n) 3 := by
  let u := x.set .rax (UInt64.ofNat (a+n))
  let y := checked x a n
  refine .step (op := .basic (.lea 0 6 1 1)) (len := 4) (next := 0x26c) (y := u)
    (fetched ok rfl) ?_ ?_
  · have ea : x.reg .rsi + (1 : UInt64) * x.reg .rcx = UInt64.ofNat (a+n) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.one_mul,UInt64.toNat_add,src,count,UInt64.toNat_ofNat']
    change some (0x26c,x.set .rax (x.reg .rsi + 1*x.reg .rcx)) = _
    rw [ea]
  refine .step (op := .basic (.cmpR 0 14)) (len := 3) (next := 0x26f) (y := y)
    (fetched ok rfl) ?_ ?_
  · have noWrap : a+n < 2^64 := by unfold hostWords at start; omega
    change some (0x26f,cmp u ((a+n)%2^64) (x.reg .r14).toNat) = _
    rw [Nat.mod_eq_of_lt noWrap,limit]; rfl
  refine .step (op := .basic (.jcc .above (-264))) (len := 6) (fetched ok rfl) ?_ .refl
  have take : (!y.cf && !y.zf) = decide (¬ a+n ≤ hostWords) := by
    apply Bool.eq_iff_iff.mpr
    simp [y,checked,cmp,State.setFlags]; omega
  change (if !y.cf && !y.zf then LinuxExec.jump 0x275 (-264) y else some (0x275,y)) = _
  rw [take]
  by_cases h : a+n ≤ hostWords
  · rw [ite_eq_left h,decide_eq_false (fun bad => bad h)]; rfl
  · rw [ite_eq_right h,decide_eq_true h]; rfl

/-- All supported sizes, even the zero count, reach the stack adjustment. -/
theorem Loaded.guards (h : Loaded bs w x ev a n) (ok : verify bs = true)
    (limit : (x.reg .r14).toNat = hostWords) (span : Span a n) :
    CheckedIO.Steps bs w.env 0x252 (operands x ev a n) 0x275 (checked (operands x ev a n) a n) 7 := by
  let u := operands x ev a n
  let v := cmp u n 0x20000
  let z := cmp v a hostWords
  have count := count_guard ok w h.count
  have first := start_guard (x := v) ok w h.source limit
  have last := end_guard (x := z) ok w h.source h.count limit span.start span.cap
  rw [ite_eq_left span.cap] at count
  rw [ite_eq_left span.start] at first
  rw [ite_eq_left span.limit] at last
  exact count.trans (first.trans last)

/-- Malformed requests take the first failing edge before changing RSP
or accessing the source. Counts above the cap fail before the LEA. -/
theorem rejected (req : Request bs w ev ip x) (ok : verify bs = true) (pkt : Packet a data ev)
    (invalid : ¬ Span a data.length) :
    Loaded bs w x ev a data.length ∧ ∃ y k,
      CheckedIO.Steps bs w.env 0x252 (operands x ev a data.length) 0x16d y k ∧
      (k = 2 ∨ k = 4 ∨ k = 7) ∧ y.mem = x.mem ∧ y.reg .rsp = x.reg .rsp ∧ CheckedIO.Bad bs w y := by
  by_cases cap : data.length ≤ 0x20000
  · have h := load req ok pkt
    let u := operands x ev a data.length
    let v := cmp u data.length 0x20000
    have count := count_guard ok w h.count
    rw [ite_eq_left cap] at count
    have first := start_guard (x := v) ok w h.source req.limit
    by_cases start : a < hostWords
    · rw [ite_eq_left start] at first
      have last := end_guard (x := cmp v a hostWords) ok w h.source h.count req.limit start cap
      rw [ite_eq_right (fun lim => invalid ⟨cap,start,lim⟩)] at last
      exact ⟨h,_,7,count.trans (first.trans last),by decide,rfl,rfl,CheckedIO.bad ok w _⟩
    · rw [ite_eq_right start] at first
      exact ⟨h,_,4,count.trans first,by decide,rfl,rfl,CheckedIO.bad ok w _⟩
  · obtain ⟨h,y,body,mem,rsp,stop⟩ := oversized req ok pkt (Nat.lt_of_not_le cap)
    exact ⟨h,y,2,body,by decide,mem,rsp,stop⟩

end FormLang.Stage2.HostPort.Print
