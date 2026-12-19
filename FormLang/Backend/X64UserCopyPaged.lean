import FormLang.Backend.X64UserCopyWord

/-!
# Linked copy over a frozen walk and byte RAM

The source uses the entry state's walk and permissions, not a separately
chosen word oracle. An aligned MOV stays in one modeled page. Even a large
page or cached prefix gives the same leaf throughout the word. The physical
RAM limit can still reject a later byte. This is a snapshot, not a proof of
TLB coherence, processor exception priority, or disjoint physical mappings.
-/
namespace FormLang.Backend.X64.UserLink
open Hardware Hardware.MemoryAccess

variable {a b i s d n j limit : Nat} {ram : Ram} {m : Image} {t u : XSt} {g : Grant}

private theorem sameIndex (page : a / 4096 = b / 4096) (k : Nat) :
    a / 2^(12+k) = b / 2^(12+k) ∧ a % 2^(12+k) / 4096 = b % 2^(12+k) / 4096 := by
  rw [Nat.pow_add,show 2^12 = (4096 : Nat) by rfl]
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_div_self, page]
  exact ⟨rfl,rfl⟩

private theorem walkPage (page : a / 4096 = b / 4096) (l base : Nat) (w u x : Bool)
    (mem : Nat → Nat) : X86.walkL a l base w u x mem = X86.walkL b l base w u x mem := by
  induction l generalizing base w u x mem with
  | zero =>
    rw [X86.walkL, X86.walkL]
    simp only [X86.idx,(sameIndex page (9*0)).1]
    rfl
  | succ l ih =>
    rw [X86.walkL, X86.walkL]
    simp only [X86.idx,(sameIndex page (9*(l+1))).1,(sameIndex page (9*(l+1))).2,ih]
    rfl

/-- Equal VPNs imply equal walk results, including A-bit updates. No PSC
coherence premise is needed to compare two lookups on one fixed snapshot. -/
theorem walk_same_page (st : X86.MSt) (page : a/4096 = b/4096) :
    X86.walkFrom st a = X86.walkFrom st b := by
  have keys : ∀ k, X86.pkey a k = X86.pkey b k := by
    intro k
    unfold X86.pkey
    rw [show 21+9*k = 12+(9+9*k) by omega]
    exact (sameIndex page _).1
  have eq : X86.start st a = X86.start st b := by simp only [X86.start,keys]
  unfold X86.walkFrom
  rw [eq, walkPage page]

private theorem alignedPage (aligned : a%8 = 0) (hi : i < 8) :
    (a+i)/4096 = a/4096 ∧ (a+i)%4096 = a%4096+i := by omega

/-- Extract a lane of the actual copied little-endian value. -/
theorem copied_lane (mem : Ram) (ps : List Nat) (k : Nat) (hk : k < ps.length) :
    MemoryAccess.decode mem ps / 256^k % 256 = (mem ps[k]).toNat := by
  induction ps generalizing k with
  | nil => contradiction
  | cons p ps ih =>
    have fits : (mem p).toNat < 256 := UInt8.toNat_lt _
    cases k with
    | zero => simp [MemoryAccess.decode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits]
    | succ k =>
      rw [MemoryAccess.decode,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt fits, Nat.zero_add]
      exact ih k (by simpa using hk)

/-- What one frozen, aligned word permission means. The access check uses
supervisor rights from the initial state, not an implicit CPL3/U=1 premise. -/
structure ReadSpan (st : X86.MSt) (limit a p : Nat) : Prop where
  leaf : ∃ l, (X86.walkFrom st a).1 = some l ∧ X86.allowed st false l.w l.u l.pk = true ∧
    p = l.frame+a%4096
  fits : p+8 ≤ limit

variable {st : X86.MSt} {p v : Nat}

private theorem lane_ok (aligned : a%8 = 0) (low : a+8 ≤ X86.KBASE) (hi : i < 8) :
    check (PagedRam.env st limit) .read (a+i) = .ok p ↔
      ∃ l, (X86.walkFrom st a).1 = some l ∧ X86.allowed st false l.w l.u l.pk = true ∧
        p = l.frame+a%4096+i ∧ p < limit := by
  obtain ⟨vpn,offset⟩ := alignedPage aligned hi
  rw [PagedRam.check_result, ite_eq_right (show ¬X86.KBASE ≤ a+i by omega),
    walk_same_page st vpn,offset]
  cases (X86.walkFrom st a).1 with
  | none => simp
  | some l =>
    by_cases pass : X86.allowed st false l.w l.u l.pk = true
    · by_cases cap : limit ≤ l.frame+a%4096+i
      · simp [PagedRam.writing,pass,← Nat.add_assoc,cap]; omega
      · simp [PagedRam.writing,pass,← Nat.add_assoc,cap]; omega
    · simp [PagedRam.writing,pass]

/-- No physical-contiguity assumption. Check only one walk and a complete
byte span, even if the physical bound is not page- or word-aligned. -/
theorem resolve_word (aligned : a%8 = 0) (low : a+8 ≤ X86.KBASE) (ps : List Nat) :
    resolve (PagedRam.env st limit) .read a 8 = .ok ps ↔
      ∃ p, ReadSpan st limit a p ∧ ps = List.range' p 8 := by
  rw [resolve_ok_iff]
  constructor
  · rintro ⟨len,lanes⟩
    obtain ⟨l,walk,pass,addr,cap⟩ := (lane_ok aligned low (by decide : 7 < 8)).mp
      (lanes 7 (by omega))
    refine ⟨l.frame+a%4096,⟨⟨l,walk,pass,rfl⟩,by omega⟩,List.ext_getElem (by simp [len]) ?_⟩
    intro k hk ok
    obtain ⟨leaf,same,_,eq,_⟩ := (lane_ok aligned low (by omega : k < 8)).mp (lanes k hk)
    rw [walk] at same; cases same
    rw [eq,List.getElem_range',Nat.one_mul]
  · rintro ⟨p,⟨⟨l,walk,pass,rfl⟩,fits⟩,rfl⟩
    refine ⟨by simp,fun k hk => ?_⟩
    have bound : k < 8 := by simpa using hk
    rw [List.getElem_range',Nat.one_mul]
    exact (lane_ok aligned low bound).mpr ⟨l,walk,pass,rfl,by omega⟩

/-- A successful aligned load yields exactly the eight consecutive RAM
bytes selected by the entry walk. -/
theorem snapshot_span (aligned : a%8 = 0) (low : a+8 ≤ X86.KBASE) :
    snapshot st limit ram a = some v ↔ ∃ p, ReadSpan st limit a p ∧
      MemoryAccess.decode ram (List.range' p 8) = v ∧ v < W64 := by
  rw [snapshot_some_iff]
  constructor
  · rintro ⟨ps,len,lanes,value,fits⟩
    obtain ⟨p,span,rfl⟩ := (resolve_word aligned low ps).mp
      ((resolve_ok_iff ..).mpr ⟨len,lanes⟩)
    exact ⟨p,span,value,fits⟩
  · rintro ⟨p,span,value,fits⟩
    have ok := (resolve_word aligned low _).mpr ⟨p,span,rfl⟩
    obtain ⟨len,lanes⟩ := (resolve_ok_iff ..).mp ok
    exact ⟨_,len,lanes,value,fits⟩

/-- The failure of an aligned word can only be a missing leaf, a denied
read or a span cut short by the physical bound. -/
theorem snapshot_denied (aligned : a%8 = 0) (low : a+8 ≤ X86.KBASE) :
    snapshot st limit ram a = none ↔ ¬∃ p, ReadSpan st limit a p := by
  constructor
  · rintro fail ⟨p,span⟩
    have ok := (resolve_word aligned low _).mpr ⟨p,span,rfl⟩
    rw [snapshot,load,ok] at fail
    contradiction
  · intro absent
    cases res : snapshot st limit ram a with
    | none => rfl
    | some v =>
      obtain ⟨p,span,_⟩ := (snapshot_span aligned low).mp res
      exact absurd ⟨p,span⟩ absent

/-- A copied destination word, including every corresponding byte and
its actual walk provenance. The address p is a physical byte address. -/
structure CopiedWord (st : X86.MSt) (limit : Nat) (ram : Ram) (src value : Nat) : Prop where
  fits : value < W64
  source : ∃ p, ReadSpan st limit src p ∧
    ∀ i < 8, value / 256^i % 256 = (ram (p+i)).toNat

private theorem from_snapshot (aligned : a%8 = 0) (low : a+8 ≤ X86.KBASE)
    (ok : snapshot st limit ram a = some v) : CopiedWord st limit ram a v := by
  obtain ⟨p,span,rfl,bound⟩ := (snapshot_span aligned low).mp ok
  refine ⟨bound,p,span,fun i hi => ?_⟩
  rw [copied_lane _ _ _ (by simpa using hi), List.getElem_range',Nat.one_mul]

/-- No source mapping premise. An aligned short read both reaches the
handler site and identifies the precise prefix of byte checks that passed.
This statement does not charge eight probes per MOV: one architectural
probe may fail, and its failed word has no associated return value. -/
structure Denied (m : Image) (limit : Nat) (ram : Ram) (t u : XSt) (s n j : Nat) : Prop where
  noSpan : ¬∃ p, ReadSpan t.m limit (s+8*j) p
  firstByte : ∃ i < 8, ∃ e,
    (∀ k < i, ∃ p, check (PagedRam.env t.m limit) .read (s+8*j+k) = .ok p) ∧
    check (PagedRam.env t.m limit) .read (s+8*j+i) = .error e
  fault : ∃ v, Run m (snapshot t.m limit ram) m.base t (m.loc 4) v (8*j+4) ∧
    m.fetch (m.loc 4) = some (.ld 0 6,3) ∧ v.r 6 = s+8*j ∧
    ¬Runtime.Memory.Valid W64 ((tight (snapshot t.m limit ram) s (t.r 7) n).read (v.r 6)) ∧
    tick m (snapshot t.m limit ram) (m.loc 4) v = some (m.loc 10,v,0) ∧
    tick m (snapshot t.m limit ram) (m.loc 10) v = some (m.loc 11,u,1)

/-- Complete copy and first-fault safety, relative to the walk at entry.
The direct-map destination uses the model's word store. RAM for the user
view must stay frozen, independent of those updates. The rival quantifies
over all partial views, not just the ones realized by this page layout. -/
theorem paged (ok : m.check = true) (grant : Owns g (snapshot t.m limit ram) s d n)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    let user := snapshot t.m limit ram
    ∃ u j, First user s n j ∧ u.r 0 = n-j ∧
      Trace m user m.base t u (8*j+5) (probes s n j, List.range' d j 8) ∧
      (∀ i < j, CopiedWord t.m limit ram (s+8*i) (u.m.mem (d-X86.KBASE+8*i))) ∧
      (∀ p, (∀ i < j, p ≠ d-X86.KBASE+8*i) → u.m.mem p = t.m.mem p) ∧
      (j < n → Denied m limit ram t u s n j) ∧
      (∀ pc v c, Run m user m.base t pc v c → Safe g user m s n j pc v ∧
        ∃ r, Run m user pc v (m.base+0x36) u r ∧ 8*j+5 = c+r) ∧
      ∀ rival : Rival s n, (probes s n j).length ≤ (rival.reads user).length := by
  have hd := Nat.le_trans grant.above grant.destination
  have hdw := Nat.lt_of_le_of_lt grant.destEnd grant.fits
  have hs := Nat.le_trans grant.sourceEnd grant.below
  have aligned := grant.sourceAligned
  obtain ⟨u,j,first,ax,tr,values,frame,_,_,extend⟩ :=
    complete ok (snapshot t.m limit ram) t s d n hd hdw hs h6 h7 h2 hc
  refine ⟨u,j,first,ax,tr,?_,frame,?_,fun pc v c part =>
    ⟨prefix_safe ok grant first tr part,extend pc v c part⟩,fun r => ?_⟩
  · intro i hi
    have := first.bound
    exact from_snapshot (by omega) (by omega) (values i hi)
  · intro short
    have miss := first.missing short
    obtain ⟨v,run,load,addr,_,bad,route,move⟩ := first_fault ok grant first short tr
    rw [← h7] at bad
    exact ⟨(snapshot_denied (by omega) (by omega)).mp miss, snapshot_none_iff.mp miss,
      v,run,load,addr,bad,route,move⟩
  · simpa [probes] using least first r

end FormLang.Backend.X64.UserLink
