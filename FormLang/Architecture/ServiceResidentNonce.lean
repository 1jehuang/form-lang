import FormLang.Architecture.ServiceResidentNonceReport
import FormLang.Architecture.ServiceResidentNonceReady
import FormLang.Architecture.ServiceResidentNonceOffer

/-! Receipt-indexed controller startup. The normal RX cut is the first
instruction *before* allocating the rest of the header stack frame. A later
header or account failure remains possible. No identity is authenticated by
recognition of a nonce. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResident ServiceResident.Raw Sys.KResident
open ServicePilotWirePoll (Status)

def Linked (x : XSt) (p : Prime.S) (st d : Status) (j : Nat) (xs : List Traffic.Op) (tag : Tag) :=
  (∃ u, Hello.Evidence x p st j false xs u ∧ tag = .rejected ∧ Traffic.stream false xs = [] ∧
    ∀ ie, Timeline x ie st d (Hello.price st j false xs.length) (.prior (Hello.terminal x p u false))) ∨
  ∃ i k n ok ys u v, Report x p st d j xs tag i k n ok ys u v

variable {ram cpu plan x p f st d limit j xs tag}

theorem linked (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (r : Receipt ram x f st d limit j xs tag) : Linked x p st d j xs tag := by
  obtain ⟨i,ok,ys,u,e,_,eq,_⟩ := Hello.linked boot set r
  rcases eq with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,silent⟩
  · obtain ⟨k,n,pass,ops,v,a⟩ := report boot set r e
    exact .inr ⟨i,k,n,pass,ops,u,v,a⟩
  · exact .inl ⟨u,e,rfl,silent,fun ie => early e set ie d⟩

/-- The actual eight received bytes agree with a header on the tape.
Consequently the old projected continuation can start from the post-MOV
memory, including its live nonce, rather than a separately installed word. -/
theorem Report.resume {i k n ok ys u v h}
    (a : Report x p st d j xs tag i k n ok ys u v) (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (valid : Header.Valid h) (input : window d 0 h.bytes.length = h.bytes)
    (full : ok = true) : v.base.m.mem 0x11b408 = h.nonce ∧
    Controller.start x h = Prime.resumed x {p with mem := v.base.m.mem}
      {h with nonce := v.base.m.mem 0x11b408} := by
  have eq := agrees a.read a.fit full valid (tape d input)
  exact ⟨(a.word full).trans eq.symm, continued boot set a.read full valid eq⟩

private theorem approved_cut {h m es y b bs t tail} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (a : Grant.Verified h m es y b bs t)
    (live : Linked x p (fun _ => 0x21) (Grant.offered t.input tail) j xs tag) :
    ∃ i u v, Result (Prime.arrive x p) u (fun _ => 0x21) (Grant.offered t.input tail) i 15 true 8 h.nonce v ∧
      v.base.m.mem 0x11b408 = h.nonce ∧
      Controller.start x h = Prime.resumed x {p with mem := v.base.m.mem}
        {h with nonce := v.base.m.mem 0x11b408} ∧
      ∀ ie, Timeline x ie (fun _ => 0x21) (Grant.offered t.input tail) 1632 (.intake p v) := by
  rcases live with ⟨u,e,_⟩ | ⟨i,k,n,ok,ys,u,v,r⟩
  · cases (e.walk.unique (now 0).1).2.1
  · obtain ⟨rfl,_,_⟩ := r.greeting.walk.unique (now n).1
    obtain ⟨rfl,rfl,rfl⟩ := r.walk.unique (now n).2
    obtain ⟨valid,input⟩ := offer a tail
    have agree := agrees r.read r.fit rfl valid (tape _ input)
    have nz : n ≠ 0 := agree ▸ valid.nonce
    have pc := (r.read.next rfl nz).1
    have size : (Traffic.receive (putLE 8 n)).length = 8 := by simp [Traffic.receive,putLE_length]
    refine ⟨7,u,v,?_,(r.word rfl).trans agree.symm,continued boot set r.read rfl valid agree,?_⟩
    · rw [agree, ← size]
      exact r.read
    intro ie
    have actual := r.all ie
    rw [terminal,ite_eq_right (show v.pc ≠ 0x1003da by rw [pc]; decide),price,
      ite_eq_left (And.intro rfl nz),size,cost,ite_eq_left rfl,ite_eq_right nz] at actual
    rw [Traffic.send,List.length_map,Hello.length] at actual
    exact actual

/-- The certified eight-byte read and its intake timeline share the same endpoint. -/
theorem approved_result {h m es y b bs t tail} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (a : Grant.Verified h m es y b bs t)
    (live : Linked x p (fun _ => 0x21) (Grant.offered t.input tail) j xs tag) :
    ∃ i u v, Result (Prime.arrive x p) u (fun _ => 0x21) (Grant.offered t.input tail) i 15 true 8 h.nonce v ∧
      ∀ ie, Timeline x ie (fun _ => 0x21) (Grant.offered t.input tail) 1632 (.intake p v) := by
  obtain ⟨i,u,v,read,_,_,path⟩ := approved_cut boot set a live
  exact ⟨i,u,v,read,path⟩

/-- Earliest accepted nonce cut for a checked offer. Applies even with
no approved turns and does not need a sufficient horizon to reach STOP. -/
theorem approved {h m es y b bs t tail} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (a : Grant.Verified h m es y b bs t)
    (live : Linked x p (fun _ => 0x21) (Grant.offered t.input tail) j xs tag) :
    ∃ v : S, v.pc = 0x11e265 ∧ v.reads = 15 ∧ v.rx = 8 ∧ v.sent = Hello.bytes ∧
      v.base.m.mem 0x11b408 = h.nonce ∧
      Controller.start x h = Prime.resumed x {p with mem := v.base.m.mem}
        {h with nonce := v.base.m.mem 0x11b408} ∧
      ∀ ie, Timeline x ie (fun _ => 0x21) (Grant.offered t.input tail) 1632 (.intake p v) := by
  obtain ⟨_,_,v,read,word,eq,path⟩ := approved_cut boot set a live
  obtain ⟨samples,count,sent⟩ := read.count
  exact ⟨v,(read.next rfl (offer a tail).1.nonce).1,samples,count,sent,word,eq,path⟩

#print axioms linked
#print axioms Report.resume
#print axioms approved_result
#print axioms approved
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
