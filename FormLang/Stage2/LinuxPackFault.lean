import FormLang.Stage2.LinuxPackHost

/-! A raw narrowing rejection is not an atomic no-op. Locate the first
oversized RAM word, run exactly through it, and characterize the partial
destination at the exit syscall. In `files.form` the caller instead checks
all narrow values before issuing this command. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt)
open Backend.Rv64 (le)
open HostPacking (Width)
open LinuxPort (addr)
open Artifact (Bytes)

variable {p : Layout} {q : Request} {f k : Nat} {x : XSt} {file : Bytes} {ws : List Nat}

private theorem first_large (hw : Width k) (bad : HostPacking.pack k ws = none) :
    ∃ pre v rest, ws = pre ++ v :: rest ∧ (∀ a ∈ pre, a < 256^k) ∧ 256^k ≤ v := by
  have large : ¬∀ v ∈ ws, v < 256^k := by
    intro fits
    have ok : HostPacking.pack k ws = some (wire k ws) :=
      HostPacking.pack_exact.mpr ⟨hw,fits,rfl⟩
    rw [bad] at ok; contradiction
  clear bad
  induction ws with
  | nil => exact (large (by simp)).elim
  | cons w ws ih =>
    by_cases good : w < 256^k
    · obtain ⟨pre,v,rest,rfl,ok,fail⟩ := ih fun all => large (List.forall_mem_cons.mpr ⟨good,all⟩)
      exact ⟨w :: pre,v,rest,rfl,List.forall_mem_cons.mpr ⟨good,ok⟩,fail⟩
    · exact ⟨[],w,ws,rfl,by simp,Nat.le_of_not_lt good⟩

/-- The byte path branches *before* STOSB. The dword path executes STOSD
before testing the high half of RAX, even on the offending element. -/
def truncated (k v : Nat) : Bytes := if k = 4 then le v 4 else []

private theorem failed_bytes (cmd : q.dir = .pack) (hw : Width q.width) (v : Nat) :
    q.loop.failedBytes v = truncated q.width v := by
  rcases hw with h | h | h <;> rw [Request.loop,h,cmd] <;> rfl

/-- RSI, RDI and RCX at the branch to `bad`, before the exit stub clobbers
RDI. The payload effect is on the final state at SYSCALL, not an unlinked
intermediate snapshot. -/
def FirstFault (P : Option Code) (p : Layout) (q : Request) (x z : XSt) : Prop :=
  ∃ pre v rest y, ramWords p x q.src q.count = pre ++ v :: rest ∧
    (∀ a ∈ pre, a < 256^q.width) ∧ 256^q.width ≤ v ∧
    Run P 0x180 x 0x16d y ∧
    Cursor y (addr q.src+8*pre.length+8)
      (addr q.dst+q.width*pre.length+(truncated q.width v).length) (rest.length+1) ∧
    z.m.mem = y.m.mem ∧ Patch p x z (addr q.dst) (wire q.width pre ++ truncated q.width v)

theorem pack_none (seed : LinuxSeed.verify file = true) (entry : Entry f q x)
    (cmd : q.dir = .pack) (bounds : q.Bounds) (hw : Width q.width)
    (buffers : Buffers p x (addr q.src) (addr q.dst) (8*q.count) (q.width*q.count))
    (cells : ∀ a ∈ ramWords p x q.src q.count, a < 2^64)
    (bad : HostPacking.pack q.width (ramWords p x q.src q.count) = none) :
    ∃ z, Rejects (image file) x z ∧ Stable x z ∧ FirstFault (image file) p q x z := by
  obtain ⟨pre,v,rest,split,ok,fail⟩ := first_large hw bad
  have nz : q.count ≠ 0 := by
    have len := ramWords_length p x q.src q.count
    rw [split,List.length_append,List.length_cons] at len
    omega
  have dims := Request.pack_dims cmd hw
  obtain ⟨_,start,dry,batch⟩ := start_batch entry bounds hw nz dims buffers
    (ramWords_length ..) cells (holds_ramWords p x q.src q.count)
  rw [split] at batch
  obtain ⟨y,steps,st,cur,patch⟩ := batch.fault (by rw [dims.2]; exact ok) (by rw [dims.2]; exact fail)
  obtain ⟨z,exit,stable,mem⟩ := exit125 (start.trans steps)
  rw [dims.1,dims.2,failed_bytes cmd hw] at cur
  rw [dims.2,failed_bytes cmd hw] at patch
  rw [verified_image seed]
  exact ⟨z,exit,dry.toStable.trans (st.trans stable),pre,v,rest,y,split,ok,fail,
    start.trans steps,cur,mem,(patch.before dry.mem).after mem⟩

/-- Exact byte-level success criterion, including the reverse direction.
Failure is witnessed by `pack_none`; the terminal states are exclusive. -/
theorem pack_exact (seed : LinuxSeed.verify file = true) (entry : Entry f q x)
    (cmd : q.dir = .pack) (bounds : q.Bounds) (hw : Width q.width)
    (buffers : Buffers p x (addr q.src) (addr q.dst) (8*q.count) (q.width*q.count))
    (cells : ∀ a ∈ ramWords p x q.src q.count, a < 2^64) (bs : Bytes) :
    HostPacking.pack q.width (ramWords p x q.src q.count) = some bs ↔
    bs.length = q.width*q.count ∧ ∃ z, Returns (image file) x z ∧ Holds p z (addr q.dst) bs := by
  constructor
  · intro ok
    obtain ⟨z,ret,_,_,patch⟩ := pack seed entry cmd bounds buffers ok
    exact ⟨by rw [HostPacking.pack_length ok,ramWords_length],z,ret,patch.wrote⟩
  · rintro ⟨len,z,ret,holds⟩
    cases value : HostPacking.pack q.width (ramWords p x q.src q.count) with
    | none =>
      obtain ⟨_,exit,_,_⟩ := pack_none seed entry cmd bounds hw buffers cells value
      exact (exit.no_return ⟨z,ret⟩).elim
    | some payload =>
      obtain ⟨_,other,_,_,patch⟩ := pack seed entry cmd bounds buffers value
      rw [ret.unique other] at holds
      exact congrArg some (patch.wrote.unique holds (by rw [HostPacking.pack_length value,
        ramWords_length,len]))

end FormLang.Stage2.LinuxPack
