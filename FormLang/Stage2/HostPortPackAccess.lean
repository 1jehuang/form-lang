import FormLang.Stage2.HostPortPackSync
import FormLang.Stage2.HostPortPackMemory

/-! A successful shadow access cannot have gone outside the arena, or
crossed a qword. Its virtual address identifies a field of one caller
word. Use the actual read or write translation of that field, without
relating the physical byte addresses to addresses in the shadow. -/
namespace FormLang.Stage2.HostPort.Pack
open Backend.X64 (XSt cell)
open Hardware MemoryAccess
open LinuxExec (State)
open LinuxPort (addr)
open SimdGuest.Host (lower)

variable {w : Window} {a b : XSt} {x : State} {p k v : Nat}

theorem Sync.read (h : Sync w a x) (pos : 0 < k) (rd : LinuxPack.read a p k = some (v,b)) :
    MemoryAccess.load w.env x.mem p k = .ok v ∧ Sync w b x ∧ v < 2^64 ∧ p < 2^64 := by
  have inside : Inside p := h.iso.inside (wr := false) (by
    unfold LinuxPack.read at rd
    split at rd
    · rename_i eq; rw [eq]; exact nofun
    · contradiction)
  have hit := h.iso.hit inside false
  have lane : p%8+k ≤ 8 := by
    by_cases lane : p%8+k ≤ 8
    · exact lane
    · simp [LinuxPack.read,hit.translate,lane] at rd
  rw [LinuxPack.read_hit hit lane] at rd
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rd)
  obtain ⟨i,hi,base,offset⟩ := inside.cellIndex
  have physical := load_field w x.mem hi lane pos
  rw [show lower i + p%8 = p from offset,← h.ram _ hi,base] at physical
  refine ⟨physical,⟨⟨h.iso.user,h.iso.keys,h.iso.pages⟩,h.reg,h.cf,h.zf,h.df,h.ram⟩,?_,?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 256)))
      (Nat.pow_le_pow_right (by decide : 0 < 256) (show k ≤ 8 by omega))
  · unfold Inside LinuxSeed.hostBase LinuxSeed.hostWords at inside; omega

theorem Sync.write (h : Sync w a x) (pos : 0 < k) (wr : LinuxPack.write a p k v = some b) :
    ∃ m, MemoryAccess.store w.env x.mem p k v = .ok m ∧ Sync w b {x with mem := m} ∧
      ∀ q, OffRAM w q → m q = x.mem q := by
  have inside : Inside p := h.iso.inside (wr := true) (by
    unfold LinuxPack.write at wr
    split at wr
    · rename_i eq; rw [eq]; exact nofun
    · contradiction)
  have hit := h.iso.hit inside true
  have lane : p%8+k ≤ 8 := by
    by_cases lane : p%8+k ≤ 8
    · exact lane
    · simp [LinuxPack.write,hit.translate,lane] at wr
  rw [LinuxPack.write_hit hit lane] at wr
  cases wr
  obtain ⟨i,hi,base,offset⟩ := inside.cellIndex
  obtain ⟨m,physical,word,frame⟩ := store_field w x.mem hi lane pos v
  rw [show lower i + p%8 = p from offset] at physical
  refine ⟨m,physical,⟨⟨h.iso.user,h.iso.keys,h.iso.pages⟩,h.reg,h.cf,h.zf,h.df,?_⟩,
    fun q off => frame q (off _ hi)⟩
  intro j hj
  change X86.upd a.m.mem (cell p) (Isa.putB (a.m.mem (cell p)) (p%8) k v) (addr j) =
    w.word m (lower j)
  rw [X86.upd,← base]
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl,h.ram i hi,word]
  have ne : addr j ≠ addr i := by unfold addr; omega
  rw [ite_eq_right ne,h.ram j hj]
  exact (word_eq (w := w) fun q hq => frame q (fullApart w hi hj same q hq)).symm

end FormLang.Stage2.HostPort.Pack
