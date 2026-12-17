import FormLang.Stage2.HostPortGuestDeep

/-!
# The nested window is not an independent staging area

From the extra byte translations, build the guest `LinuxExec.Window` at
exactly `w.sp - 256`. From low to high the new words are the indirect CALL
slot, 27 guest homes, saved R14, R15 and RBP. The dispatch CALL word is
immediately above them. The whole upper RAM half retains its old physical
addresses. No virtual or physical stack alignment is assumed.
-/
namespace FormLang.Stage2.HostPort.Deep
open Hardware MemoryAccess LinuxSeed
open LinuxExec (bank arena Owned)
open SimdGuest.Host (lower)

/-- Addresses used for the new frame, including its three saved GPRs. -/
def Cell (w : Window) (a : Nat) : Prop := w.sp-256 ≤ a ∧ a+8 ≤ w.sp-8

def places (w : Window) (a : Nat) : List Nat :=
  if a+256 < w.sp then w.ps a else (List.range' a 8).map (stackByte w)

variable {w : Window} {a b p i : Nat} (d : Deep w 248)

include d in
theorem space : 256 ≤ w.sp := by
  have h := d.room
  unfold hostBase hostWords at h; omega

include d in
theorem above : guestBase + 8*guestWords ≤ w.sp-256 := by
  have h := d.room
  rw [Nat.sub_sub] at h
  exact h

include d in
theorem ram_places (hi : i < guestWords) : places w (arena i) = w.ps (arena i) := by
  have := d.above
  exact ite_eq_left (by unfold arena; omega)

theorem cell_places (h : Cell w a) : places w a = (List.range' a 8).map (stackByte w) :=
  ite_eq_right (by unfold Cell at h; omega)

include d in
theorem home (hi : i ≤ 26) : Cell w (bank (w.sp-256) i) := by
  have := d.space; unfold Cell bank; omega

include d in
theorem slot : Cell w (w.sp-256) := by have := d.space; unfold Cell; omega

include d in
theorem resolve_cell (ha : Cell w a) (k : Access) :
    resolve w.env k a 8 = .ok (places w a) := by
  rw [cell_places ha,resolve_ok_iff]
  refine ⟨by simp,?_⟩
  intro j hj
  rw [List.getElem_map,List.getElem_range',Nat.one_mul]
  simp only [List.length_map,List.length_range'] at hj
  unfold Cell at ha
  exact d.maps (by omega) (by omega) k

theorem within (ha : Cell w a) (hp : p ∈ places w a) :
    ∃ v, a ≤ v ∧ v < a+8 ∧ p = stackByte w v := by
  rw [cell_places ha] at hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hv
  exact ⟨v,by omega,by omega,rfl⟩

include d in
theorem confined (ha : Cell w a) (hp : p ∈ places w a) : Private w p ∧ OffRAM w p := by
  obtain ⟨v,lo,hi,rfl⟩ := within ha hp
  unfold Cell at ha
  exact ⟨d.deep (by omega) (by omega),d.off (by omega) (by omega)⟩

include d in
theorem separate (ha : Cell w a) (hb : Cell w b) (gap : a+8 ≤ b ∨ b+8 ≤ a) :
    ∀ p ∈ places w b, p ∉ places w a := by
  intro p hpb hpa
  obtain ⟨v,lo,hi,rfl⟩ := within ha hpa
  obtain ⟨u,lo',hi',eq⟩ := within hb hpb
  unfold Cell at ha hb
  have := d.inj (by omega) (by omega) (by omega) (by omega) eq
  omega

include d in
theorem distinct (ha : Cell w a) : (places w a).Nodup := by
  rw [cell_places ha,List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul] at eq
  simp only [List.length_map,List.length_range'] at hi hj
  unfold Cell at ha
  exact Nat.add_left_cancel (d.inj (by omega) (by omega) (by omega) (by omega) eq)

include d in
theorem not_guest (ha : Cell w a) (hi : i < guestWords) (hp : p ∈ places w a) :
    p ∉ w.ps (arena i) := by
  rw [← upper]
  apply (d.confined ha hp).2
  unfold guestWords hostWords at *; omega

def window : LinuxExec.Window where
  env := w.env
  sp := w.sp-256
  above := d.above
  canonical := by have := w.canonical; omega
  ps := places w
  read := by
    intro a ha
    rcases ha with own | eq
    · cases own with
      | reg hr => exact d.resolve_cell (d.home hr) _
      | ram hi => rw [d.ram_places hi]; exact w.read _ (.inl (.ram hi))
    · rw [eq]; exact d.resolve_cell d.slot _
  write := by
    intro a ha
    cases ha with
    | reg hr => exact d.resolve_cell (d.home hr) _
    | ram hi => rw [d.ram_places hi]; exact w.write _ (.ram hi)
  distinct := by
    intro a ha
    cases ha with
    | reg hr => exact d.distinct (d.home hr)
    | ram hi => rw [d.ram_places hi]; exact w.distinct _ (.ram hi)
  apart := by
    intro a b ha hb diff
    cases ha with
    | reg hr =>
      rcases hb with own | eq
      · cases own with
        | reg hs => exact d.separate (d.home hr) (d.home hs) (by unfold bank at *; omega)
        | ram hi =>
          rw [d.ram_places hi]
          exact fun _ hp h => d.not_guest (d.home hr) hi h hp
      · rw [eq]; exact d.separate (d.home hr) d.slot (.inr (by unfold bank; omega))
    | ram hi =>
      rw [d.ram_places hi]
      rcases hb with own | eq
      · cases own with
        | reg hr => exact fun _ hp => d.not_guest (d.home hr) hi hp
        | ram hj => rw [d.ram_places hj]; exact w.apart _ _ (.ram hi) (.inl (.ram hj)) diff
      · rw [eq]; exact fun _ hp => d.not_guest d.slot hi hp

theorem ram_word (hi : i < guestWords) (m : Ram) :
    d.window.word m (arena i) = w.word m (lower (guestWords+i)) := by
  change MemoryAccess.decode m (places w (arena i)) = _
  rw [d.ram_places hi,upper]; rfl

theorem store (ha : Cell w a) (m : Ram) (v : UInt64) :
    MemoryAccess.store w.env m a 8 v.toNat = .ok (d.window.put m a v.toNat) := by
  rw [MemoryAccess.store,d.resolve_cell ha]; rfl

theorem load (ha : Cell w a) (m : Ram) :
    MemoryAccess.load w.env m a 8 = .ok (d.window.word m a) := by
  rw [MemoryAccess.load,d.resolve_cell ha]; rfl

theorem read_put (ha : Cell w a) (m : Ram) (v : UInt64) :
    d.window.word (d.window.put m a v.toNat) a = v.toNat := by
  have len := ((resolve_ok_iff ..).mp (d.resolve_cell ha .write)).1
  change MemoryAccess.decode (encode m v.toNat (places w a)) (places w a) = _
  rw [YmmMemory.decode_encode _ _ _ (d.distinct ha),len,Nat.mod_eq_of_lt v.toNat_lt]

theorem equal {m m' : Ram} (h : ∀ p ∈ places w a, m p = m' p) :
    d.window.word m a = d.window.word m' a := by
  change MemoryAccess.decode m (places w a) = MemoryAccess.decode m' (places w a)
  generalize places w a = ps at h ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    rw [MemoryAccess.decode,MemoryAccess.decode,h.1,ih h.2]

theorem other (ha : Cell w a) (hb : Cell w b) (gap : a+8 ≤ b ∨ b+8 ≤ a) (m : Ram) (v : Nat) :
    d.window.word (d.window.put m a v) b = d.window.word m b :=
  d.equal fun p hp => encode_frame _ _ _ _ (d.separate ha hb gap p hp)

end FormLang.Stage2.HostPort.Deep
