import FormLang.Architecture.ServiceOutcome

/-! Instantiate all eight quota bodies, including their entry states. The
account ledger is a separate memory projection: each native pair uses the
quota ABI seed, and each end_service guard reads the corresponding guest
lane's real reset result. No assumption of a successful quota call is needed. -/
namespace FormLang.Architecture.ServiceAccounts
open Backend.X64 Sys Sys.KBootQuota ServiceRun ServiceCertificate
open Quota.Low (Entry Effect Fits seed reenter)

variable {b : Image} {uart : Receipt.Bytes} {i : Bool} {B : Nat} {lsr : Nat → Nat}
  {m n r : KAdmission.Mem}

private theorem init (a : Launch r m i n)
    (fits : ∀ j, 0xc0040 ≤ j → j < 0xc0040 + 14 → m j < 2^64) :
    Entry (seed (setup m i) i) (setup m i) i := by
  have small := a.1
  apply Quota.Low.witness
  · intro j hj
    unfold setup select Isa.upd
    split
    · omega
    split
    · decide
    split
    · cases i <;> decide
    rcases hj with h|h
    · contradiction
    · exact fits _ h.1 h.2
  · rw [setup,Isa.upd,ite_eq_left rfl]; omega

def Launched (b : Image) (i : Bool) (m n : KAdmission.Mem) := ∃ f z t,
  Effect b i .reserve (seed (setup m i) i) f t 1 ∧
  Effect b i .dispatch (reenter i f) z n 1

private theorem beginBoth (cert : PairedImage.accept b) (start : Start r m n) :
    (∃ w u, Reset r m 0xc0040 14 w ∧ Launched b false w u ∧ Launched b true u n) ∧ Fits n := by
  obtain ⟨w,u,clear,a,_,d⟩ := start
  have ⟨_,_,_,eq⟩ := clear
  have entry := init a (fun j lo hi => by rw [eq,ite_eq_left ⟨lo,hi⟩]; decide)
  obtain ⟨f,z,t,res,_,disp,_⟩ := Quota.Low.launch cert a _ entry
  have fit : Fits u := by obtain ⟨_,_,_,_,_,post⟩ := disp; exact post.fits
  obtain ⟨g,y,q,res',_,disp',_⟩ := Quota.Low.launch cert d _ (init d (fun j lo hi => fit j (.inr ⟨lo,hi⟩)))
  refine ⟨⟨w,u,clear,⟨f,z,t,res,disp⟩,g,y,q,res',disp'⟩,?_⟩
  obtain ⟨_,_,_,_,_,post⟩ := disp'; exact post.fits

def Retired (l : Lane b i B lsr) (r m n : KAdmission.Mem) := ∃ w f z,
  Reset r m (data i) 1024 w ∧
  Effect b i .finish (seed (select w i) i) f n 1 ∧
  Effect b i .reserve (reenter i f) z n 0 ∧
  ServiceLifecycle.endService l.y.m.mem (l.y.r 3) f z = some i

private theorem retireLane (ok : ServiceCapstone.check b = some uart) (l : Lane b i B lsr)
    (scratch : KAdmission.Mem) {fuel} (live : Held m i fuel false) (fits : Fits m) :
    ∃ n, Retired l scratch m n ∧ Held n i fuel true ∧ Same (!i) m n ∧ Fits n := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  obtain ⟨n,ret,done,peer,_⟩ := KBootQuota.retire scratch live
  obtain ⟨w,reset,pair⟩ := Quota.Low.retire cert ret
  have ⟨_,_,_,eq⟩ := reset
  have entry : Entry (seed (select w i) i) (select w i) i := by
    apply Quota.Low.witness
    · intro j hj
      rw [select,Isa.upd]; split
      · cases i <;> decide
      rw [eq]; split
      · decide
      exact fits _ hj
    · have off : saved i ≠ base + Kernel.CUR ∧ saved i < data i := by cases i <;> decide
      rw [select,Isa.upd,ite_eq_right off.1,eq,ite_eq_right (by omega),live.1]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right live.2.1 1) (by decide)
  obtain ⟨f,z,u,finish,_,replay,_⟩ := pair _ entry
  obtain ⟨v,reset',call,_⟩ := ret
  obtain ⟨_,_,_,eq'⟩ := reset'
  have same : w = v := funext fun j => (eq j).trans (eq' j).symm
  rw [← same] at call
  have post := ServiceLifecycle.finish_post cert entry call finish
  refine ⟨n,⟨w,f,z,reset,?_,replay,?_⟩,done,peer,post.fits⟩
  · obtain ⟨body,k,d,e,s,_⟩ := finish; exact ⟨body,k,d,e,s,post⟩
  · obtain ⟨_,_,_,_,_,reject⟩ := replay
    simp [ServiceLifecycle.endService,l.scan ok,ServiceLifecycle.guards_pass done post reject]

def Closed (p : Pair b B lsr) (r m : KAdmission.Mem) := ∃ a d,
  Retired p.a r m a ∧ Retired p.d r a d ∧
  ∀ j, Held d j (job b (KBootQuota.job j)).code.length true ∧ BootQuotaChain.NoReplay d j

theorem close {b uart B lsr} (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    (scratch : KAdmission.Mem) {m : KAdmission.Mem}
    (live : ∀ j, Held m j (job b (KBootQuota.job j)).code.length false) (fits : Fits m) :
    Closed p scratch m := by
  obtain ⟨a,ra,done,peer,fit'⟩ := retireLane ok p.a scratch (live false) fits
  obtain ⟨d,rd,done',peer',_⟩ := retireLane ok p.d scratch ((live true).move peer) fit'
  refine ⟨a,d,ra,rd,?_⟩
  intro j
  have h : Held d j (job b (KBootQuota.job j)).code.length true := by cases j; exact done.move peer'; exact done'
  exact ⟨h,BootQuotaChain.noReplay h⟩

def Checked (p : Pair b B lsr) (r : KAdmission.Mem) := ∃ w u n a d,
  Reset r (BootPair.initialWord b) 0xc0040 14 w ∧ Launched b false w u ∧ Launched b true u n ∧
  Retired p.a r n a ∧ Retired p.d r a d ∧
  ∀ j, Held d j (job b (KBootQuota.job j)).code.length true ∧ BootQuotaChain.NoReplay d j

theorem checked (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr) (scratch : KAdmission.Mem) :
    Checked p scratch := by
  have valid := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  have gasEq (j) : gas b j = (job b (KBootQuota.job j)).code.length :=
    (gas_word b j).trans (inputs valid _).gas
  have size (j) : gas b j ≤ 256 := by rw [gasEq]; exact (inputs valid _).len
  obtain ⟨n,start,live⟩ := KBootQuota.start scratch (BootPair.initialWord b) size
  obtain ⟨⟨w,u,reset,one,two⟩,fit⟩ := beginBoth (gate valid).1 start
  obtain ⟨a,d,closed⟩ := close ok p scratch (fun j => gasEq j ▸ live j) fit
  exact ⟨w,u,n,a,d,reset,one,two,closed⟩

end FormLang.Architecture.ServiceAccounts
