import FormLang.Stage2.HostPortGuestWindow
import FormLang.Stage2.HostPortRel

/-!
# The actual nested host window

`Deep w 256` accounts for 248 bytes below the caller's dispatch CALL
plus the nested host's own potential dispatch CALL. The latter word is
not part of `Deep.window`, so its byte translations must also be selected
here. No second RAM, alignment, physical contiguity or new environment.
-/
namespace FormLang.Stage2.HostPort.Deep
open Hardware.MemoryAccess
open LinuxSeed (hostBase hostWords guestWords)
open LinuxExec (Owned bank arena)
open SimdGuest.Host (lower)

variable {w : Window} {a b i p : Nat} (d : Deep w 256)

/-- Exactly the part of the translation used by the private launcher. -/
theorem frame (d : Deep w 256) : Deep w 248 := d.shorten (by decide)

include d in
theorem host_space : 264 ≤ w.sp := by
  have := d.room
  unfold hostBase hostWords at this; omega

private def hostPlaces (w : Window) (a : Nat) :=
  if a+264 < w.sp then w.ps a else (List.range' a 8).map (stackByte w)

private theorem at_cell (ha : Cell w a) : hostPlaces w a = places w a := by
  rw [cell_places ha]; exact ite_eq_right (by unfold Cell at ha; omega)

include d in
private theorem at_ram (hi : i < hostWords) : hostPlaces w (lower i) = w.ps (lower i) := by
  have := d.room
  unfold lower
  exact ite_eq_left (by unfold hostBase hostWords at *; omega)

include d in
private theorem at_owned (ha : Owned (w.sp-256) a ∨ a = w.sp-256) :
    hostPlaces w a = places w a := by
  rcases ha with own | eq
  · cases own with
    | reg hr => exact at_cell (d.frame.home hr)
    | ram hi =>
      rw [d.frame.ram_places hi,← upper]
      exact d.at_ram (by unfold guestWords hostWords at *; omega)
  · rw [eq]; exact at_cell d.frame.slot

include d in
private theorem separate_low (hi : i < guestWords) (ha : Owned (w.sp-256) a ∨ a = w.sp-256) :
    ∀ p ∈ hostPlaces w a, p ∉ hostPlaces w (lower i) := by
  have full := Nat.lt_trans hi (by decide : guestWords < hostWords)
  rw [d.at_owned ha,d.at_ram full]
  rcases ha with own | eq
  · cases own with
    | reg hr => exact fun _ hp => (d.frame.confined (d.frame.home hr) hp).2 _ full
    | ram hj => rw [d.frame.ram_places hj]; exact w.separate _ _ hi (.inl (.ram hj))
  · rw [eq]; exact fun _ hp => (d.frame.confined d.frame.slot hp).2 _ full

private theorem frame_env : d.frame.window.env = w.env := by unfold Deep.window; rfl

/-- Same RAM translations and RSP shifted by 256, with the nested bank
and both return slots resolved from the additional stack translations. -/
def host : Window where
  env := w.env
  sp := w.sp-256
  above := d.frame.above
  canonical := d.frame.window.canonical
  ps := hostPlaces w
  read := by
    intro a ha
    rw [d.at_owned ha,← d.frame_env]; exact d.frame.window.read _ ha
  write := by
    intro a ha
    rw [d.at_owned (.inl ha),← d.frame_env]; exact d.frame.window.write _ ha
  distinct := by intro a ha; rw [d.at_owned (.inl ha)]; exact d.frame.window.distinct _ ha
  apart := by
    intro a b ha hb ne
    rw [d.at_owned (.inl ha),d.at_owned hb]
    exact d.frame.window.apart _ _ ha hb ne
  lowRead := by
    intro i hi
    rw [d.at_ram (Nat.lt_trans hi (by decide))]; exact w.lowRead _ hi
  lowWrite := by
    intro i hi
    rw [d.at_ram (Nat.lt_trans hi (by decide))]; exact w.lowWrite _ hi
  lowDistinct := by
    intro i hi
    rw [d.at_ram (Nat.lt_trans hi (by decide))]; exact w.lowDistinct _ hi
  lowApart := by
    intro i j hi hj ne
    rw [d.at_ram (Nat.lt_trans hi (by decide)),d.at_ram (Nat.lt_trans hj (by decide))]
    exact w.lowApart _ _ hi hj ne
  separate := fun _ _ => d.separate_low

theorem host_env : d.host.env = w.env := by unfold host; rfl

theorem host_sp : d.host.sp = w.sp-256 := rfl

theorem host_ram (hi : i < hostWords) : d.host.ps (lower i) = w.ps (lower i) := d.at_ram hi

theorem host_cell (ha : Cell w a) : d.host.ps a = places w a := at_cell ha

theorem host_slot : d.host.ps (d.host.sp-8) = (List.range' (w.sp-256-8) 8).map (stackByte w) :=
  ite_eq_right (by have := d.host_space; rw [d.host_sp]; omega)

theorem host_word (hi : i < hostWords) (m : Ram) :
    d.host.word m (lower i) = w.word m (lower i) := by
  unfold LinuxExec.Window.word; rw [d.host_ram hi]

theorem host_frame_word (ha : Cell w a) (m : Ram) :
    d.host.word m a = d.frame.window.word m a := by
  unfold LinuxExec.Window.word; rw [d.host_cell ha]; rfl

theorem host_mapped {m data} : Mapped d.host m data ↔ Mapped w m data := by
  constructor
  · exact fun h i hi => (d.host_word hi _).symm.trans (h i hi)
  · exact fun h i hi => (d.host_word hi _).trans (h i hi)

theorem host_off {p} : OffRAM d.host p ↔ OffRAM w p := by
  unfold OffRAM
  constructor
  · intro h i hi; rw [← d.host_ram hi]; exact h i hi
  · intro h i hi; rw [d.host_ram hi]; exact h i hi

end FormLang.Stage2.HostPort.Deep
