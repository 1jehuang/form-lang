import FormLang.Stage2.HostPortPackTLB
import FormLang.Stage2.HostedFileContract
import FormLang.Stage2.HostPortLanding
import FormLang.Stage2.HostPortPackPatch

/-!
# Returned file transfers in the isolated word model

The argument slots and payload are read from the same RAM. The checked
loop determines both the return offset and the destination patch. This is
execution in the proof-only cached model, from dispatch up to (not through)
RET. It does not assume the caller uses identity translations.
-/
namespace FormLang.Stage2.HostPort.Pack
open Artifact (Bytes)
open Backend.X64 (XSt)
open HostedFile (St Slots transfer octets bytes bytes_length cells_length)
open HostPacking (Width)
open LinuxPack (Holds Patch wire ramWords holds_ramWords unpack_length fits64)
open LinuxPort (addr)
open LinuxSeed (hostWords hostBase)

variable {bs : Bytes} {x : XSt} {s : St}

private theorem byte_span {w : Nat} (hw : Width w) (n : Nat) : w*n ≤ 8*n :=
  Nat.mul_le_mul_right _ (by unfold Width at hw; omega)

private theorem rounded {a w n : Nat} (span : a+n ≤ hostWords) (hw : Width w) :
    a + (w*n+7)/8 ≤ hostWords := by
  have := byte_span hw n
  omega

/-- The store that issued the command did not change any source word. -/
private theorem source {cmd src n : Nat}
    (pre : ∀ i, i < hostWords → x.m.mem (identity.phys (addr i)) = (transfer s cmd).before i)
    (low : 9999 < src) (span : src+n ≤ hostWords) :
    Holds identity x (addr src) (octets s.mem src n) := by
  have words : ramWords identity x src n = HostPath.cells s.mem src n := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [pre _ (by omega)]
    exact ite_eq_right (by omega)
  rw [octets,← words]
  exact holds_ramWords identity x src n

private theorem landing (q : LinuxPack.Request) (args : Slots s q.dst q.src q.count q.width)
    (nz : 0 < q.count) (hw : Width q.width) :
    Landing bs (transfer s q.dir.id) q.loop.done := by
  have count : s.mem 9997 ≠ 0 := by rw [args.count_eq]; exact Nat.ne_of_gt nz
  rw [LinuxPack.Request.loop]
  rcases hw with one | four | eight
  · rw [one]; cases q.dir
    · exact .pack1 rfl count (args.width_eq.trans one)
    · exact .unpack1 rfl count (args.width_eq.trans one)
  · rw [four]; cases q.dir
    · exact .pack4 rfl count (args.width_eq.trans four)
    · exact .unpack4 rfl count (args.width_eq.trans four)
  · rw [eight]
    have cmd : q.dir.id = 5 ∨ q.dir.id = 6 := by cases q.dir <;> decide
    exact .done cmd (.inr (args.width_eq.trans eight))

/-- Keep the selected loop's exact exit when composing dispatch and the
nonempty batch. Word-span separation suffices in either direction. -/
private theorem execute (q : LinuxPack.Request) {i o : Nat} {ws : List Nat}
    (ok : LinuxSeed.verify bs = true) (iso : Isolated x.m) (df : x.df = false)
    (rdx : x.r 2 = q.dir.id) (limit : x.r 14 = hostWords) (base : x.r 15 = hostBase)
    (pre : ∀ j, j < hostWords → x.m.mem (identity.phys (addr j)) = (transfer s q.dir.id).before j)
    (args : Slots s q.dst q.src q.count q.width)
    (dstOK : q.dst+q.count ≤ hostWords) (srcOK : q.src+q.count ≤ hostWords) (nz : 0 < q.count)
    (apart : q.dst+q.count ≤ q.src ∨ q.src+q.count ≤ q.dst) (hw : Width q.width)
    (dims : q.loop.input = i ∧ q.loop.output = o) (len : ws.length = q.count)
    (fits : ∀ v ∈ ws, v < 256^i) (input : Holds identity x (addr q.src) (wire i ws))
    (small : ∀ v ∈ ws, v < 256^o) :
    ∃ y, LinuxPack.Run (LinuxPack.image bs) 0x180 x q.loop.done y ∧ LinuxPack.Stable x y ∧
      Landing bs (transfer s q.dir.id) q.loop.done ∧ Patch identity x y (addr q.dst) (wire o ws) := by
  have entry : LinuxPack.Entry 0x10013000 q x := by
    refine ⟨iso.page,df,rdx,limit,base,(pre 9995 (by decide)).trans args.dst_eq,
      (pre 9996 (by decide)).trans args.src_eq,(pre 9997 (by decide)).trans args.count_eq,
      (pre 9998 (by decide)).trans args.width_eq,?_⟩
    unfold hostWords at dstOK srcOK
    unfold Width at hw
    omega
  have bounds : q.Bounds := ⟨by omega,by omega,dstOK,srcOK⟩
  have buffers : LinuxPack.Buffers identity x (addr q.src) (addr q.dst) (i*q.count) (o*q.count) := by
    have widths := q.loop.widths
    rw [dims.1,dims.2] at widths
    have src := byte_span widths.1 q.count
    have dst := byte_span widths.2 q.count
    exact ⟨iso.mapped srcOK src,iso.mapped dstOK dst,by unfold addr; omega⟩
  have nonzero := Nat.ne_of_gt nz
  obtain ⟨_,start,dry,batch⟩ := LinuxPack.start_batch entry bounds hw nonzero dims buffers len fits input
  obtain ⟨y,steps,stable,_,patch⟩ := batch.finish (by rw [dims.2]; exact small)
  rw [LinuxPack.Loop.pc,len,ite_eq_right nonzero] at steps
  rw [dims.2] at patch
  rw [LinuxPack.verified_image ok]
  exact ⟨y,start.trans steps,dry.toStable.trans stable,landing q args nz hw,patch.before dry.mem⟩

/-- For each nonempty transfer admitted by the file service, the isolated
machine reaches the command's own RET and realizes every returned word,
including the old high bytes of the last partially packed word. -/
theorem cached {bs : Bytes} {ev : Event} {x : XSt}
    (ok : LinuxSeed.verify bs = true) (allowed : HostedFile.Allowed ev)
    (cmd : ev.command = 5 ∨ ev.command = 6) (iso : Isolated x.m) (df : x.df = false)
    (rdx : x.r 2 = ev.command) (limit : x.r 14 = hostWords) (base : x.r 15 = hostBase)
    (pre : ∀ i, i < hostWords → x.m.mem (identity.phys (addr i)) = ev.before i)
    (bound : HostPort.Bounded ev.before) :
    ∃ exit y, LinuxPack.Run (LinuxPack.image bs) 0x180 x exit y ∧ LinuxPack.Stable x y ∧
      Landing bs ev exit ∧ ∀ i, i < hostWords → y.m.mem (identity.phys (addr i)) = ev.after i := by
  cases allowed with
  | sys s r => change 4 = 5 ∨ 4 = 6 at cmd; omega
  | @pack s dst src n w data args _ low dstOK srcOK nz apart packed =>
    let q : LinuxPack.Request := ⟨.pack,dst,src,n,w⟩
    obtain ⟨hw,fits,repr⟩ := HostPacking.pack_exact.mp packed
    obtain ⟨y,run,stable,land,patch⟩ := execute q ok iso df rdx limit base pre args dstOK srcOK nz
      apart hw (LinuxPack.Request.pack_dims rfl hw) (cells_length s.mem src n) (fits64 hw fits)
      (source pre low srcOK) fits
    refine ⟨_,y,run,stable,land,?_⟩
    rw [args.pack_after low packed]
    apply patch_bytes pre bound
    · rw [HostPacking.pack_length packed,cells_length]
      exact rounded dstOK hw
    · rw [repr]; exact patch
  | @unpack s dst src n w args _ low dstOK srcOK nz apart hw =>
    let q : LinuxPack.Request := ⟨.unpack,dst,src,n,w⟩
    let data := bytes s.mem src (w*n)
    have len : data.length = w*n := bytes_length ..
    have input : Holds identity x (addr src) data := (source pre low (rounded srcOK hw)).take (w*n)
    obtain ⟨_,fits,repr⟩ := HostPacking.pack_exact.mp (HostPacking.pack_unpack hw len)
    rw [repr] at input
    have small := fits64 hw fits
    obtain ⟨y,run,stable,land,patch⟩ := execute q ok iso df rdx limit base pre args dstOK srcOK nz
      apart hw (LinuxPack.Request.unpack_dims rfl hw) (unpack_length w n data) fits input small
    refine ⟨_,y,run,stable,land,?_⟩
    rw [args.unpack_after low]
    exact patch_words pre bound (by rw [unpack_length]; exact dstOK) small patch

end FormLang.Stage2.HostPort.Pack
