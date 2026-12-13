import FormLang.Backend.X64GuestShim
import FormLang.Backend.X64GuestWrapperLow
import FormLang.Backend.X64GuestExit

/-!
# A single resumed job through its two result stores

Start at the first instruction after the initial yield. Use the same selected
job for the low-address argument loads, CALL, saved-register frame, actual
metered guest and stores at the return site. The writable data and stack
translations are explicit hypotheses, not assertions that a cold boot is warm.
No IDT or serial semantics. This theorem concerns uninterrupted completion.
-/
namespace FormLang.Backend.X64.Guest.Call
open Sys KBootPages KService KInvoke PairedService Placement Low.Wrapper
open Dispatch.Low (Stable)

structure Start (b : ByteArray) (t : Tenant) (x : XSt) : Prop where
  ready : Shim.Ready b t x
  stack : StackHit t x.m
  write : Exit.Writable t x.m
  ptr : x.r 12 = dataVA t
  rsp : x.r RSP = 0x205000

private theorem keepStack {x y : XSt} {t} (s : Stable x y) (w : StackHit t x.m) : StackHit t y.m := by
  simpa only [StackHit, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap, s.ac, s.pkru] using w

private theorem keepWrite {x y : XSt} {t} (s : Stable x y) (w : Exit.Writable t x.m) : Exit.Writable t y.m := by
  simpa only [Exit.Writable, X86.pcid, X86.allowed, s.tlb, s.cr3, s.cpl, s.smap, s.ac, s.pkru] using w

def result (t : Tenant) (v : XSt) : Response :=
  if v.m.mem (dataPA t) = 1 then .result (UInt8.ofNat (v.m.mem (dataPA t+8))) else .invalid

/-- The call's frame and output stores cannot affect any other job's two pages. -/
theorem complete {b t q x} (h : Input b t q) (start : Start b t x)
    (bytes : Shim.check b) (exitBytes : Exit.check b) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12 ∧
      XSteps Invoke.program 0 y exitPC z n ∧ address t z = 0x200039 ∧
      n + 1 ≤ 95*q.code.length + 76 ∧
      let v := Exit.publish (exec1 .ret z)
      ((v.m.mem (dataPA t) = 0 ∧ v.m.mem (dataPA t + 8) = 0) ∨
        (v.m.mem (dataPA t) = 1 ∧ v.m.mem (dataPA t + 8) < 256)) ∧
      result t v = (engine q.input q.code).elim .invalid Response.result ∧
      predict b t = some (result t v) ∧
      (∀ p, privateByte (peer t) p → v.m.mem p = x.m.mem p) ∧
      Exit.decode ((b.extract 0x19039 0x19044).data.toList.drop 9) = some (.interrupt 129,2) := by
  obtain ⟨y,shim,p⟩ := Shim.stage h bytes start.ready start.ptr start.rsp
  have e : Entry b t q y := ⟨p.entry.hit,keepStack p.stable start.stack,p.stack,p.direction,
    p.arg,p.ptr,p.len,p.gas,p.fit,p.entry.payload⟩
  obtain ⟨z,n,run,r⟩ := execute h e
  have ptr : (exec1 .ret z).r 12 = dataVA t := by
    have hz := r.restored 12 (by decide)
    have hy := p.saved 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    change z.r 12 = dataVA t
    exact hz.trans (hy.trans start.ptr)
  have wr := keepWrite (p.stable.trans r.stable) start.write
  have a : address t z = 0x200039 := by
    rw [r.intact,address,show stackPA t top = Shim.slotPA t from rfl,p.ret]; rfl
  refine ⟨y,z,n,shim,run,a,by have := r.bound; omega,?_⟩
  intro v
  have obs : result t v = response z := by
    obtain ⟨ok,val,_⟩ := Exit.output (x := exec1 .ret z) wr ptr
    unfold result v
    rw [ok,val]; rfl
  refine ⟨?_,obs.trans r.answer,by rw [obs,r.predicted],?_,(Exit.decoded exitBytes).2.2⟩
  · obtain ⟨ok,val,_⟩ := Exit.output (x := exec1 .ret z) wr ptr
    unfold v; rw [ok,val]; exact r.canonical
  intro j hj
  have outside : Outside t j := by
    cases t <;> simp [Outside,stackPA,top,pageVA,privateByte,peer,root] at hj ⊢ <;> omega
  have ne : j ≠ Shim.slotPA t := by
    cases t <;> simp [Shim.slotPA,privateByte,peer,root] at hj ⊢ <;> omega
  have frame := Exit.peer_frame (x := exec1 .ret z) wr ptr j hj
  exact frame.trans ((r.outside _ outside).trans (by rw [p.store,X86.upd,ite_eq_right ne]))


/-- Initial register and cached-page witness for both tenants. Cache entries
are intentionally dirty; raw non-dirty entries need a separate store walk. -/
def warm (b : ByteArray) (t : Tenant) (rest : Nat → Nat) : XSt :=
  let x := Shim.cache b t rest
  {m := {x.m with
    reg := fun i => if i = 12 then dataVA t else if i = RSP then 0x205000 else 0
    tlb := fun q v => if q = 0 ∧ v = X86.vpn (dataVA t) then some (2^63 + dataPA t + 70)
                      else x.m.tlb q v }}

theorem warm_start (b t rest) : Start b t (warm b t rest) := by
  let x := warm b t rest
  have data : ∀ j, j < 259 → x.m.mem (dataPA t + 8*j) = entry b (root t+4) j :=
    (Shim.cached b t rest).data
  have write : Exit.Writable t x.m := by
    refine ⟨rfl,2^63 + dataPA t + 70,?_,?_,?_,?_⟩
    all_goals try simp only [x,warm,Shim.cache,Low.input,X86.look,X86.pcid,X86.allowed]
    all_goals cases t <;> decide
  have hit : Low.Hit t x.m := by
    refine ⟨rfl,2^63 + dataPA t + 70,?_,?_,?_⟩
    all_goals try simp only [x,warm,Shim.cache,Low.input,X86.look,X86.pcid,X86.allowed]
    all_goals cases t <;> decide
  have stack : StackHit t x.m := by
    refine ⟨2^63 + (root t+5)*4096 + 70,?_,?_,?_,?_⟩
    · simp only [x,warm,Shim.cache,Low.input,X86.look,X86.pcid]; cases t <;> decide
    · cases t <;> decide
    · cases t <;> decide
    · intro w; simp only [X86.allowed,x,warm,Shim.cache,Low.input]; cases w <;> cases t <;> decide
  have st : Shim.Writable t x.m := by
    obtain ⟨v,l,d,f,a⟩ := stack
    exact ⟨v,l,d,a true,f⟩
  refine ⟨⟨hit,st,?_,rfl,data⟩,stack,write,rfl,rfl⟩
  intro r
  simp only [warm,XSt.r]
  split
  · cases t <;> decide
  · split <;> decide

end FormLang.Backend.X64.Guest.Call
