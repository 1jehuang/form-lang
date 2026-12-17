import FormLang.Stage2.HostPortNestedWindow

/-! Resolve the nested dispatch CALL slot and transfer any additional
mapped depth. Neither assertion requires a global stack mapping. -/
namespace FormLang.Stage2.HostPort.Deep
open Hardware.MemoryAccess
open LinuxExec (bank)

variable {w : Window} {a p n : Nat} (d : Deep w 256)

private theorem slot_access (k : Access) :
    resolve d.host.env k (d.host.sp-8) 8 = .ok (d.host.ps (d.host.sp-8)) := by
  rw [d.host_env,d.host_slot,d.host_sp,resolve_ok_iff]
  refine ⟨by simp,?_⟩
  intro j hj
  rw [List.getElem_map,List.getElem_range',Nat.one_mul]
  simp only [List.length_map,List.length_range'] at hj
  have := d.host_space
  exact d.maps (by omega) (by omega) k

theorem slot_within (hp : p ∈ d.host.ps (d.host.sp-8)) :
    ∃ v, w.sp-8-256 ≤ v ∧ v < w.sp-256 ∧ p = stackByte w v := by
  rw [d.host_slot] at hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hv
  have := d.host_space
  exact ⟨v,by omega,by omega,rfl⟩

private theorem slot_distinct : (d.host.ps (d.host.sp-8)).Nodup := by
  rw [d.host_slot,List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj eq
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul] at eq
  simp only [List.length_map,List.length_range'] at hi hj
  have := d.host_space
  exact Nat.add_left_cancel (d.inj (by omega) (by omega) (by omega) (by omega) eq)

theorem slot_apart (ha : Cell w a) (hp : p ∈ places w a) : p ∉ d.host.ps (d.host.sp-8) := by
  intro hit
  obtain ⟨v,lo,hi,rfl⟩ := within ha hp
  obtain ⟨u,lo',hi',eq⟩ := d.slot_within hit
  unfold Cell at ha
  have := d.inj (by omega) (by omega) (by omega) (by omega) eq
  omega

theorem host_cut : d.host.sp-8 = w.sp-8-256 := by
  rw [d.host_sp,Nat.sub_sub,Nat.sub_sub,Nat.add_comm 256]

theorem host_stack : Stack d.host where
  room := by rw [d.host_cut]; exact d.room
  read := d.slot_access _
  write := d.slot_access _
  distinct := d.slot_distinct
  stack := by
    intro p hp
    rw [d.host_sp,d.host_cell d.frame.slot] at hp
    exact d.slot_apart d.frame.slot hp
  bank := by
    intro r hr p hp
    rw [d.host_sp,d.host_cell (d.frame.home hr)] at hp
    exact d.slot_apart (d.frame.home hr) hp
  ram := by
    intro i hi p hp hit
    rw [d.host_ram hi] at hp
    obtain ⟨v,lo,lt,rfl⟩ := d.slot_within hit
    exact d.off lo (by omega) i hi hp

/-- All protected bytes of the inner host lie inside these 256 bytes.
This lemma is independent of how bytes further down are mapped. -/
theorem host_protected (away : ∀ v, w.sp-8-256 ≤ v → v < w.sp-8 → p ≠ stackByte w v) :
    p ∉ d.host.ps d.host.sp ∧ p ∉ d.host.ps (d.host.sp-8) ∧
      ∀ r, r ≤ 26 → p ∉ d.host.ps (bank d.host.sp r) := by
  have cell {a} (ha : Cell w a) : p ∉ d.host.ps a := by
    rw [d.host_cell ha]
    intro hp
    obtain ⟨v,lo,hi,eq⟩ := within ha hp
    unfold Cell at ha
    exact away v (by omega) (by omega) eq
  refine ⟨cell d.frame.slot,?_,fun _ hr => cell (d.frame.home hr)⟩
  intro hp
  obtain ⟨v,lo,hi,eq⟩ := d.slot_within hp
  exact away v lo (by omega) eq

theorem host_byte (a : Nat) : stackByte d.host a = stackByte w a := by
  unfold stackByte; rw [d.host_env]

/-- Exactly `n` additional bytes below the nested CALL remain available
from `256+n` translated bytes below the outer dispatch CALL. -/
theorem host_deep (all : Deep w (256+n)) : Deep d.host n := by
  have low : d.host.sp-8-n = w.sp-8-(256+n) := by
    rw [d.host_cut,Nat.sub_sub (w.sp-8)]
  have lo {v} (h : d.host.sp-8-n ≤ v) : w.sp-8-(256+n) ≤ v := by rw [← low]; exact h
  have hi {v} (h : v < d.host.sp-8) : v < w.sp-8 := by
    rw [d.host_cut] at h; exact Nat.lt_of_lt_of_le h (Nat.sub_le ..)
  refine ⟨by rw [low]; exact all.room,?_,?_,?_,?_⟩
  · intro a l h k
    rw [d.host_env,d.host_byte]
    exact all.maps (lo l) (hi h) k
  · intro a l h
    rw [d.host_off,d.host_byte]
    exact all.off (lo l) (hi h)
  · intro a l h
    rw [d.host_byte]
    apply d.host_protected
    intro b lb hb eq
    rw [← d.host_cut] at lb
    have lower := lo (Nat.le_trans (Nat.sub_le _ _) lb)
    have same := all.inj (lo l) (hi h) lower hb eq
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le h lb)) same
  · intro a b la ha lb hb eq
    rw [d.host_byte,d.host_byte] at eq
    exact all.inj (lo la) (hi ha) (lo lb) (hi hb) eq

end FormLang.Stage2.HostPort.Deep
