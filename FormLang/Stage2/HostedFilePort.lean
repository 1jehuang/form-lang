import FormLang.Stage2.HostedFileRun
import FormLang.Stage2.HostPath
import FormLang.Stage2.LinuxMetadataCalls
import FormLang.Stage2.LinuxPack

/-! Returned packets, independent of the control flow of slot 20. A syscall
can change its own private result buffer and RAX. Commands 5 and 6 instead
use RAM at the actual source and destination in the four argument words.
These functions describe word effects only. Valid spans and narrowability
of the *issued* commands are separate proof obligations, as are the OS
interpretation of the snapshots and access to the translated memory. -/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)
open HostPath (cells)
open LinuxPack (wire)

/-- Raw Linux result and post-syscall RAM words at absolute word offsets.
A negative errno is an unsigned 64-bit encoding, not an absent event. -/
structure Reply where
  rc : Nat
  words : Mem
  rc_lt : rc < 2^64
  bounded : Bounded words

def Reply.fields (r : Reply) : LinuxMetadata.Fields :=
  ⟨(r.words 54000, r.words 54001), r.words 54003 % 2^32, r.words 54006⟩

def Reply.regular (r : Reply) := LinuxMetadata.regular r.rc r.fields

def call (m : Mem) : LinuxPort.Call :=
  ⟨m 9980, m 9981, m 9982, m 9983, m 9984, m 9985, m 9986⟩

/-- Frame around the post-kernel observation. The whole private region may
be observed even after a short or failed transfer. No syscall may alter the
caller, the packed names or an unrelated scratch buffer. -/
def kernel (m : Mem) (r : Reply) : Mem := fun i =>
  if m 9980 = 5 ∨ m 9980 = 262 then
    if 54000 ≤ i ∧ i < 54018 then r.words i else m i
  else if m 9980 = 318 then
    if 55000 ≤ i ∧ i < 55002 then r.words i else m i
  else if m 9980 = 0 then
    if 10000000 ≤ i ∧ i < 12000000 then r.words i else m i
  else if m 9980 = 17 then
    if 12000000 ≤ i ∧ i < 14000000 then r.words i else m i
  else m i

def sys (s : St) (r : Reply) : Event :=
  let m := Isa.upd s.mem 9999 4
  ⟨4, m, Isa.upd (kernel m r) 9987 r.rc⟩

def octets (m : Mem) (a n : Nat) : Bytes := wire 8 (cells m a n)

def bytes (m : Mem) (a n : Nat) : Bytes := (octets m a ((n+7)/8)).take n

/-- Replace whole destination words, leaving the rest of memory unchanged. -/
def place (m : Mem) (a : Nat) (ws : List Nat) : Mem := fun i =>
  if h : a ≤ i ∧ i < a + ws.length then ws[i-a]'(by omega) else m i

/-- The last qword keeps all bytes beyond the requested length. In
particular the caller, not the launcher, must clear any padding. -/
def putBytes (m : Mem) (a : Nat) (bs : Bytes) : Mem :=
  let n := (bs.length+7)/8
  place m a (HostPacking.unpack 8 (bs ++ (octets m a n).drop bs.length) n)

def transport (m : Mem) (cmd dst src count width : Nat) : Mem :=
  if cmd = 5 then putBytes m dst (wire width (cells m src count))
  else place m dst (HostPacking.unpack width (bytes m src (width*count)) count)

def transfer (s : St) (cmd : Nat) : Event :=
  let m := Isa.upd s.mem 9999 cmd
  ⟨cmd, m, transport m cmd (m 9995) (m 9996) (m 9997) (m 9998)⟩

namespace Run
variable {p q : Cursor} {s t : St} {es : List Event}

theorem sys (r : Reply) (tail : Run p (serve s (HostedFile.sys s r).after) q t es) :
    Run (.scalar (.store (.lit 9999) (.lit 4)) :: p) s q t (HostedFile.sys s r :: es) :=
  port _ tail

theorem pack (tail : Run p (serve s (transfer s 5).after) q t es) :
    Run (.scalar (.store (.lit 9999) (.lit 5)) :: p) s q t (transfer s 5 :: es) :=
  port _ tail

theorem unpack (tail : Run p (serve s (transfer s 6).after) q t es) :
    Run (.scalar (.store (.lit 9999) (.lit 6)) :: p) s q t (transfer s 6 :: es) :=
  port _ tail

end Run

variable {s : St} {i : Nat}

@[simp] theorem sys_rc (s : St) (r : Reply) : (sys s r).after 9987 = r.rc := rfl

theorem sys_stat (r : Reply) (op : s.mem 9980 = 5 ∨ s.mem 9980 = 262)
    (lo : 54000 ≤ i) (hi : i < 54018) : (sys s r).after i = r.words i := by
  change (if i = 9987 then r.rc else kernel (Isa.upd s.mem 9999 4) r i) = _
  rw [ite_eq_right (by omega),kernel,show Isa.upd s.mem 9999 4 9980 = s.mem 9980 from rfl,
    ite_eq_left op,ite_eq_left ⟨lo,hi⟩]

theorem sys_stat_frame (r : Reply) (op : s.mem 9980 = 5 ∨ s.mem 9980 = 262)
    (off : i ≠ 9987) (cmd : i ≠ 9999) (away : i < 54000 ∨ 54018 ≤ i) :
    (sys s r).after i = s.mem i := by
  change (if i = 9987 then r.rc else kernel (Isa.upd s.mem 9999 4) r i) = _
  rw [ite_eq_right off,kernel,show Isa.upd s.mem 9999 4 9980 = s.mem 9980 from rfl,
    ite_eq_left op,ite_eq_right (by omega),Isa.upd,ite_eq_right cmd]

theorem place_one (m : Mem) (a v : Nat) : place m a [v] = Isa.upd m a v := by
  funext i
  by_cases eq : i = a
  · subst i; simp [place,Isa.upd]
  · simp [place,Isa.upd,eq,show ¬(a ≤ i ∧ i < a+1) by omega]

theorem transfer_after (s : St) (cmd : Nat) :
    (transfer s cmd).after = transport (Isa.upd s.mem 9999 cmd) cmd
      (s.mem 9995) (s.mem 9996) (s.mem 9997) (s.mem 9998) := rfl

theorem unpack_mode (dst : s.mem 9995 = 55000) (src : s.mem 9996 = 54003)
    (count : s.mem 9997 = 1) (width : s.mem 9998 = 4) :
    (transfer s 6).after = Isa.upd (Isa.upd s.mem 9999 6) 55000 (s.mem 54003 % 2^32) := by
  rw [transfer_after,dst,src,count,width,transport,ite_eq_right (by decide)]
  have mode : bytes (Isa.upd s.mem 9999 6) 54003 (4*1) = Backend.Rv64.le (s.mem 54003) 4 := rfl
  rw [mode,LinuxMetadata.mode_word,place_one]

end FormLang.Stage2.HostedFile
