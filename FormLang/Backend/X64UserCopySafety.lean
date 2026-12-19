import FormLang.Backend.X64UserCopyTrace
import FormLang.RuntimeMemory

/-!
# First-fault safety and optimality for the linked user-copy model

One probe reads one user quadword, including a failed probe. Competitors
must report the correct remainder on *every* frozen partial word view.
Even this weaker task needs all the probes of the actual copy. This is
not a cycle claim or a lower bound with page-level permission hints.
-/
namespace FormLang.Backend.X64.UserLink
open Runtime.Memory (Region Attempt Valid)

abbrev View := Nat → Option Nat

structure Rival (s n : Nat) where
  reads : View → List Nat
  remaining : View → Nat
  depends : ∀ a b, (∀ p ∈ reads a, b p = a p) → remaining b = remaining a
  correct : ∀ v, ∃ j, First v s n j ∧ remaining v = n-j

variable {s d n j c : Nat} {user : View} {m : Image} {t u : XSt}

theorem First.unique (a : First user s n j) (b : First user s n k) : j = k := by
  have aj := a.bound
  have bk := b.bound
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact absurd (a.missing (by omega)) (b.present j lt)
  · exact eq
  · exact absurd (b.missing (by omega)) (a.present k gt)

/-- Flipping just the availability of an unobserved word changes the
required remainder. The competitor need not be memory safe or sequential. -/
theorem must_probe (first : First user s n j) (r : Rival s n) :
    probes s n j ⊆ r.reads user := by
  intro a mem
  obtain ⟨i,lt,rfl⟩ := List.mem_range'.mp mem
  by_cases hit : s + 8*i ∈ r.reads user
  · exact hit
  have idx : i < j ∨ (i = j ∧ j < n) := by split at lt <;> omega
  let change : View := fun p => if p = s + 8*i then
      (if user p = none then some 0 else none) else user p
  have agree := r.depends user change (fun p h => by
    have ne : p ≠ s + 8*i := by rintro rfl; contradiction
    simp [change,ne])
  obtain ⟨k,other,remains⟩ := r.correct change
  obtain ⟨b,orig,actual⟩ := r.correct user
  obtain rfl := first.unique orig
  have je := first.bound
  have ke := other.bound
  have eq : k = j := by omega
  subst k
  exfalso
  rcases idx with lt | ⟨rfl,lt⟩
  · exact other.present i lt (by simp [change, first.present i lt])
  · simpa [change, first.missing lt] using other.missing lt

theorem least (first : First user s n j) (r : Rival s n) :
    (if j < n then j+1 else j) ≤ (r.reads user).length := by
  have nd : (probes s n j).Nodup := List.nodup_range' 8
  simpa [probes] using nd.length_le_of_subset (must_probe first r)

/-- A single strategy for all views, not a different optimizer per input. -/
def copied (user : View) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if user s = none then 0 else copied user (s+8) k + 1

theorem counted (user : View) (s n : Nat) : First user s n (copied user s n) := by
  induction n generalizing s with
  | zero => exact ⟨by simp [copied],by simp [copied],by simp [copied]⟩
  | succ n ih =>
    rw [copied]
    split
    · rename_i miss; exact ⟨by omega,by simp,by simp [miss]⟩
    · exact First.more (by assumption) (ih (s+8))

def strategy (s n : Nat) : Rival s n where
  reads := fun a => probes s n (copied a s n)
  remaining := fun a => n - copied a s n
  correct := fun v => ⟨_,counted v s n,rfl⟩
  depends := by
    intro a b same
    have prev := counted a s n
    have agree : First b s n (copied a s n) := by
      refine ⟨prev.bound,?_,?_⟩
      · intro i hi
        rw [same _ (List.mem_range'.mpr ⟨i,by split <;> omega,rfl⟩)]
        exact prev.present i hi
      · intro lt
        rw [same _ (List.mem_range'.mpr ⟨_,by rw [ite_eq_left lt]; exact Nat.lt_succ_self _,rfl⟩)]
        exact prev.missing lt
    rw [(counted b s n).unique agree]

structure Grant where
  src : Region
  dst : Region
  srcToken : Nat
  dstToken : Nat

def Grant.read (g : Grant) (a : Nat) : Attempt := ⟨g.src,g.srcToken,a,8,8,.read⟩
def Grant.write (g : Grant) (a : Nat) : Attempt := ⟨g.dst,g.dstToken,a,8,8,.write⟩

/-- Virtual grant for a private destination and a source reservation. Only
present source words must be initialized. Grant does not imply page presence. -/
structure Owns (g : Grant) (user : View) (s d n : Nat) : Prop where
  liveSrc : g.src.live = true
  srcToken : g.srcToken = g.src.token
  readable : g.src.readable = true
  source : g.src.base ≤ s
  sourceEnd : s + 8*n ≤ g.src.base + g.src.size
  below : g.src.base + g.src.size ≤ X86.KBASE
  sourceAligned : s % 8 = 0
  present : ∀ i < n, user (s+8*i) ≠ none → ∀ k < 8, g.src.initialized (s+8*i+k)
  liveDst : g.dst.live = true
  dstToken : g.dstToken = g.dst.token
  writable : g.dst.writable = true
  above : X86.KBASE ≤ g.dst.base
  destination : g.dst.base ≤ d
  destEnd : d + 8*n ≤ g.dst.base + g.dst.size
  fits : g.dst.base + g.dst.size < W64
  destAligned : d % 8 = 0
  distinct : g.srcToken ≠ g.dstToken

variable {g : Grant}

private theorem Owns.writes (a : Owns g user s d n) (hi : i < n) :
    Valid W64 (g.write (d+8*i)) := by
  have align := a.destAligned
  have lo := a.destination
  have bound := a.destEnd
  exact ⟨a.liveDst,a.dstToken,Nat.le_of_lt a.fits,Nat.zero_lt_succ _,Nat.zero_lt_succ _,
    by change (d+8*i)%8 = 0; omega, by change g.dst.base ≤ d+8*i; omega,
    by change d+8*i+8 ≤ g.dst.base + g.dst.size; omega,a.writable⟩

private theorem Owns.reads (a : Owns g user s d n) (hi : i < n) (present : user (s+8*i) ≠ none) :
    Valid W64 (g.read (s+8*i)) := by
  have align := a.sourceAligned
  have lo := a.source
  have bound := a.sourceEnd
  exact ⟨a.liveSrc,a.srcToken,Nat.le_trans a.below (by decide),Nat.zero_lt_succ _,Nat.zero_lt_succ _,
    by change (s+8*i)%8 = 0; omega, by change g.src.base ≤ s+8*i; omega,
    by change s+8*i+8 ≤ g.src.base + g.src.size; omega,a.readable,a.present i hi present⟩

/-- A refused read cannot be disguised as a successful authorized load.
The handler resumes at the result move, not RET, without a register change. -/
theorem recoverable (ok : m.check = true) (done : Run m user pc v q u c)
    (last : m.fetch q = some (.ret,1)) (read : m.fetch pc = some (.ld rd ra,w))
    (low : v.r ra < X86.KBASE) (missing : user (v.r ra) = none) :
    pc = m.loc 4 ∧ tick m user pc v = some (m.loc 10,v,0) := by
  cases done with
  | stop => rw [last] at read; cases read
  | step act _ =>
    by_cases pos : pc = m.loc 4
    · subst pc; exact ⟨rfl,by simp [tick,read,low,missing,recovery ok]⟩
    · simp [tick,read,low,missing,recovery ok,pos] at act

/-- At every prefix, before retirement, each store is valid. Reads are
valid on present words. The only alternative is an in-span missing word
at the first fault, with a zero-retirement path to the result move. -/
def Safe (g : Grant) (user : View) (m : Image) (s n j : Nat) (pc : Int) (v : XSt) : Prop :=
  (∀ a r w, m.fetch pc = some (.st a r,w) → Valid W64 (g.write (v.r a))) ∧
  (∀ r a w, m.fetch pc = some (.ld r a,w) →
    (user (v.r a) ≠ none ∧ Valid W64 (g.read (v.r a))) ∨
    (user (v.r a) = none ∧ j < n ∧ v.r a = s+8*j ∧ pc = m.loc 4 ∧
      tick m user pc v = some (m.loc 10,v,0)))

theorem prefix_safe (ok : m.check = true) (grant : Owns g user s d n)
    (first : First user s n j) (tr : Trace m user p t u c (probes s n j,List.range' d j 8))
    (part : Run m user p t pc v b) : Safe g user m s n j pc v := by
  have bound := first.bound
  constructor
  · intro a r w read
    have inRange : v.r a ∈ List.range' d j 8 := (tr.covers part read).2 List.mem_cons_self
    obtain ⟨k,lt,eq⟩ := List.mem_range'.mp inRange
    rw [eq]; exact grant.writes (i := k) (by omega)
  · intro r a w read
    have inRange : v.r a ∈ probes s n j := (tr.covers part read).1 List.mem_cons_self
    obtain ⟨k,lt,eq⟩ := List.mem_range'.mp inRange
    have idx : k < j ∨ (k = j ∧ j < n) := by split at lt <;> omega
    rcases idx with good | ⟨rfl,short⟩
    · left; rw [eq]; exact ⟨first.present k good,grant.reads (by omega) (first.present k good)⟩
    · have low : v.r a < X86.KBASE := by have := grant.sourceEnd; have := grant.below; omega
      have miss : user (v.r a) = none := by rw [eq]; exact first.missing short
      obtain ⟨q,all,ret⟩ := tr.run
      obtain ⟨_,tail,_⟩ := part.extend all (by simp [tick,ret,advance])
      exact Or.inr ⟨miss,short,eq,recoverable ok tail ret read low miss⟩

/-- The same optimal strategy models the attempted addresses and remainder
of this installed leaf for every allowed input, including length zero. -/
theorem installed (ok : m.check = true) (grant : Owns g user s d n)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    let k := copied user s n
    ∃ u, u.r 0 = (strategy s n).remaining user ∧
      Trace m user m.base t u (8*k+5) ((strategy s n).reads user, List.range' d k 8) ∧
      (∀ pc v c, Run m user m.base t pc v c → Safe g user m s n k pc v) ∧
      ∀ rival : Rival s n, ((strategy s n).reads user).length ≤ (rival.reads user).length := by
  have hd := Nat.le_trans grant.above grant.destination
  have hdw := Nat.lt_of_le_of_lt grant.destEnd grant.fits
  have hs := Nat.le_trans grant.sourceEnd grant.below
  obtain ⟨u,j,first,ax,tr⟩ := exact_trace ok user t s d n hd hdw hs h6 h7 h2 hc
  have same := first.unique (counted user s n)
  subst j
  exact ⟨u,ax,tr,fun _ _ _ part => prefix_safe ok grant first tr part,fun rival => by
    simpa [strategy,probes] using least first rival⟩

/-- Exact spans suffice. Neither the missing word nor any destination byte
needs to start initialized. This is a model witness, not a physical grant. -/
def tight (user : View) (s d n : Nat) : Grant :=
  ⟨⟨1,s,8*n,true,true,false,false,fun a => user (s+8*((a-s)/8)) ≠ none⟩,
    ⟨2,d,8*n,true,false,true,false,fun _ => False⟩,1,2⟩

theorem tight_owns (user : View) (sa : s % 8 = 0) (da : d % 8 = 0) (hd : X86.KBASE ≤ d)
    (hdw : d+8*n < W64) (hs : s+8*n ≤ X86.KBASE) : Owns (tight user s d n) user s d n := by
  refine ⟨rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _,hs,sa,?_,rfl,rfl,rfl,hd,Nat.le_refl _,
    Nat.le_refl _,hdw,da,show (1 : Nat) ≠ 2 by decide⟩
  intro i _ present k lt
  change user (s+8*((s+8*i+k-s)/8)) ≠ none
  rw [show (s+8*i+k-s)/8 = i by omega]; exact present

theorem missing_invalid (miss : user (s+8*j) = none) (d n : Nat) :
    ¬Valid W64 ((tight user s d n).read (s+8*j)) := by
  intro valid
  obtain ⟨_,_,_,_,_,_,_,_,_,ready⟩ := valid
  have init := ready 0 (Nat.zero_lt_succ _)
  change user (s+8*((s+8*j+0-s)/8)) ≠ none at init
  rw [show (s+8*j+0-s)/8 = j by omega] at init
  exact init miss

/-- Reading a projected address witnesses a reachable *pre-state*,
not merely an address satisfying a numeric bound. -/
theorem Trace.read {log : Log} (tr : Trace m user p t u c log) (seen : a ∈ log.1) :
    ∃ q v b rd ra w, Run m user p t q v b ∧ m.fetch q = some (.ld rd ra,w) ∧ v.r ra = a := by
  induction tr with
  | done => contradiction
  | @step p t q v u n c log i w fetch act rest ih =>
    by_cases later : a ∈ log.1
    · obtain ⟨r,y,k,rd,ra,b,run,ins,addr⟩ := ih later
      exact ⟨r,y,k+n,rd,ra,b,.step act run,ins,addr⟩
    · cases i <;> simp [observe,later] at seen
      exact ⟨_,_,0,_,_,_,.stop,fetch,seen.symm⟩

/-- Each short copy actually reaches the first missing word. Its load is
not a valid initialized read under the tight grant. The linked table takes
it to the result move without retiring, with one instruction left to RET. -/
theorem first_fault (ok : m.check = true) (grant : Owns g user s d n)
    (first : First user s n j) (short : j < n)
    (tr : Trace m user m.base t u (8*j+5) (probes s n j,List.range' d j 8)) :
    ∃ v, Run m user m.base t (m.loc 4) v (8*j+4) ∧
      m.fetch (m.loc 4) = some (.ld 0 6,3) ∧ v.r 6 = s+8*j ∧ user (v.r 6) = none ∧
      ¬Valid W64 ((tight user s d n).read (v.r 6)) ∧
      tick m user (m.loc 4) v = some (m.loc 10,v,0) ∧
      tick m user (m.loc 10) v = some (m.loc 11,u,1) := by
  have seen : s+8*j ∈ probes s n j := List.mem_range'.mpr ⟨j,by simp [short],rfl⟩
  obtain ⟨pc,v,b,rd,ra,w,part,fetch,addr⟩ := tr.read seen
  have miss := first.missing short
  rcases (prefix_safe ok grant first tr part).2 _ _ _ fetch with present | missing
  · exact absurd (addr ▸ miss : user (v.r ra) = none) present.1
  obtain ⟨bad,_,_,rfl,fault⟩ := missing
  have load : m.fetch (m.loc 4) = some (.ld 0 6,3) := (decode (k := 4) (i := .ld 0 6) ok rfl).1
  rw [load] at fetch; cases fetch
  have move := issue (t := v) (user := user) (k := 10) (q := 11) (i := .movR 0 2)
    ok rfl (by simp [UserLd]) rfl
  have ret : m.fetch (m.loc 11) = some (.ret,1) := (decode (k := 11) (i := .ret) ok rfl).1
  obtain ⟨q,run,last⟩ := tr.run
  obtain ⟨k,tail,cost⟩ := part.extend run (by simp [tick,last,advance])
  have path : Run m user (m.loc 4) v (m.loc 11) (exec1 (.movR 0 2) v) 1 :=
    .step fault (.step move .stop)
  obtain ⟨_,rfl,rfl⟩ := tail.unique path (by simp [tick,last,advance]) (by simp [tick,ret,advance])
  rw [show b = 8*j+4 by omega] at part
  exact ⟨v,part,load,addr,bad,by rw [addr]; exact missing_invalid miss _ _,fault,move⟩

end FormLang.Backend.X64.UserLink
