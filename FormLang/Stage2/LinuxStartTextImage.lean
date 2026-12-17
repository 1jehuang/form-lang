import FormLang.Stage2.HostPortGuestBytes

/-! The resource pointer, count and widened words as read from the immutable
RX image. Use the same aligned little-endian qword reader as `invoke`. None
of the words are premises on the initial writable RAM. -/
namespace FormLang.Stage2.LinuxStart.Text
open Artifact (Bytes)
open LinuxSeed (verify imageBase hostBase resourceWords hostText slice bytes)
open HostPort.Invoke (rx)

variable {bs : Bytes} {i n off : Nat} {ws : List Nat}

private theorem unpack_word (hi : i < n) :
    (HostPacking.unpack 8 bs n)[i]? = some (HostPacking.value (slice bs (8*i) 8)) := by
  induction i generalizing n bs with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [HostPacking.unpack,List.getElem?_cons_succ,ih (Nat.lt_of_succ_lt_succ hi),
        slice,slice,List.drop_drop,show 8 + 8*i = 8*(i+1) by omega]

/-- Read inside an aligned section. Its length and the image bound rule out
an incomplete final qword, which the ELF reader would otherwise ignore. -/
private theorem rx_words (wire : slice bs off (8*ws.length) = bytes ws)
    (aligned : off % 8 = 0) (fits : off + 8*ws.length ≤ bs.length)
    (small : ∀ v ∈ ws, v < 2^64) (hi : i < ws.length) :
    rx bs (imageBase + off + 8*i) = some ws[i] := by
  have atWord : (off + 8*i)/8 < bs.length/8 := by omega
  have eq : (LinuxSeed.unpack (bytes ws))[i]? = some ws[i] := by
    rw [LinuxSeed.unpack_bytes small,List.getElem?_eq_getElem hi]
  rw [LinuxSeed.unpack_eq,LinuxSeed.bytes_length,Nat.mul_div_cancel_left _ (by decide),
    unpack_word hi,← wire,LinuxSeed.slice_slice _ _ _ _ _ (by omega)] at eq
  rw [rx,Nat.add_assoc,ite_eq_left (by omega),Nat.add_sub_cancel_left,LinuxSeed.unpack_eq,
    unpack_word atWord,show 8*((off+8*i)/8) = off + 8*i by omega]
  exact eq

/-- RX operands of the two absolute MOVs and the entire REP source range. -/
structure Payload (bs : Bytes) (src : Nat) (ws : List Nat) : Prop where
  ptr : rx bs (imageBase+0x400) = some src
  count : rx bs (imageBase+0x408) = some ws.length
  read : ∀ i (hi : i < ws.length), rx bs (src+8*i) = some ws[i]
  endOfFile : src + 8*ws.length = imageBase + bs.length
  below : imageBase + bs.length < hostBase
  size : ws.length ≤ 32768
  small : ∀ v ∈ ws, v < 2^64

theorem payload (ok : verify bs = true) : ∃ src, Payload bs src (resourceWords hostText) := by
  obtain ⟨b,shipped,file⟩ := LinuxSeed.verify_iff.mp ok
  have sec := LinuxSeed.sections file
  have bounds := shipped.valid.bounds
  have count := shipped.valid.count
  have ends := sec.endOfFile
  let src := imageBase + LinuxSeed.offset b.modules
  have below : imageBase + bs.length < hostBase := by rw [sec.file]; exact bounds.2.2
  have ptr : src < 2^64 := by unfold src; unfold hostBase at below; omega
  have desc (i : Nat) := rx_words (i := i) (ws := [src,b.resources.length]) sec.descriptor (by decide)
    (by rw [sec.file]; exact Nat.le_trans (by decide : 0x400 + 8*2 ≤ 2560) bounds.1)
    (by simp [ptr]; omega)
  have small (v) (mem : v ∈ b.resources) : v < 2^64 := by
    have := shipped.valid.ascii v mem; omega
  rw [← shipped.resources]
  refine ⟨src,desc 0 (by simp),desc 1 (by simp),?_,?_,below,count,small⟩
  · exact fun _ hi => rx_words sec.resources (by unfold LinuxSeed.offset LinuxSeed.span; omega)
      (Nat.le_of_eq ends) small hi
  · unfold src; rw [← ends,Nat.add_assoc]

end FormLang.Stage2.LinuxStart.Text
