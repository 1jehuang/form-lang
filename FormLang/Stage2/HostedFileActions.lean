import FormLang.Stage2.HostedFileContract

/-! A chronological projection of the *actual* event list. Each entry
fixes the reached command, not just its syscall number or return code.
Unused trailing Linux arguments are the live words at the call site. -/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)
open HostPath (cells)

inductive Action where
  | «meta» (site : LinuxMetadata.Site) (reply : Reply)
  | io (site : LinuxFile.Site) (fd size : Nat) (reply : Reply)
  | pack (dst src n width : Nat) (bs : Bytes)
  | unpack (dst src n width : Nat)

def ioCall (m : Mem) (fd size : Nat) : LinuxFile.Site → LinuxPort.Call
  | .input => ⟨0, fd, LinuxPort.addr 10000000, size+1, m 9984, m 9985, m 9986⟩
  | .write => ⟨1, fd, LinuxPort.addr 10000000, size, m 9984, m 9985, m 9986⟩
  | .pread => ⟨17, fd, LinuxPort.addr 12000000, size, 0, m 9985, m 9986⟩
  | .close => ⟨3, fd, m 9982, m 9983, m 9984, m 9985, m 9986⟩

theorem ioCall_eq (f x fd size site) :
    ioCall (LinuxPort.word f x) fd size site = LinuxFile.call f x fd size site := by
  cases site <;> rfl

inductive Recorded : Event → Action → Prop where
  | «meta» (s : St) (r : Reply) (site : LinuxMetadata.Site)
      (args : call s.mem = LinuxMetadata.call s.mem site) : Recorded (sys s r) (.meta site r)
  | io (s : St) (r : Reply) (site : LinuxFile.Site) (fd size : Nat)
      (args : call s.mem = ioCall s.mem fd size site) : Recorded (sys s r) (.io site fd size r)
  | pack {s : St} {dst src n w : Nat} {bs : Bytes} (args : Slots s dst src n w)
      (packed : HostPacking.pack w (cells s.mem src n) = some bs)
      (ok : Allowed (transfer s 5)) : Recorded (transfer s 5) (.pack dst src n w bs)
  | unpack {s : St} {dst src n w : Nat} (args : Slots s dst src n w)
      (ok : Allowed (transfer s 6)) : Recorded (transfer s 6) (.unpack dst src n w)

inductive Records : List Event → List Action → Prop where
  | nil : Records [] []
  | cons {e a es ops} (head : Recorded e a) (tail : Records es ops) : Records (e :: es) (a :: ops)

def statActions (site : LinuxMetadata.Site) (r : Reply) : List Action :=
  .meta site r :: if r.rc = 0 then [.unpack 55000 54003 1 4] else []

variable {e : Event} {a : Action} {es fs : List Event} {ops more : List Action}

theorem Recorded.allowed (h : Recorded e a) : Allowed e := by
  cases h with
  | «meta» | io => exact .sys _ _
  | pack _ _ ok | unpack _ ok => exact ok

theorem Records.single (one : Recorded e a) : Records [e] [a] := .cons one .nil

theorem Records.append (l : Records es ops) (r : Records fs more) :
    Records (es ++ fs) (ops ++ more) := by
  induction l with
  | nil => exact r
  | cons head _ ih => exact .cons head ih

theorem Records.returned (h : Records es ops) : Returned es := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.allowed ih

theorem Records.length (h : Records es ops) : es.length = ops.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Records.at_index (h : Records es ops) {i : Nat} (index : ops[i]? = some a) :
    ∃ ev, es[i]? = some ev ∧ Recorded ev a := by
  induction h generalizing i with
  | nil => simp at index
  | cons head _ ih =>
    cases i with
    | zero => cases Option.some.inj index; exact ⟨_,rfl,head⟩
    | succ i => exact ih index

theorem Records.event (h : Records es ops) (mem : a ∈ ops) : ∃ e ∈ es, Recorded e a := by
  obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ev,hit,ok⟩ := h.at_index index
  exact ⟨ev,List.mem_iff_getElem?.mpr ⟨i,hit⟩,ok⟩

theorem Records.action (h : Records es ops) (mem : e ∈ es) : ∃ a ∈ ops, Recorded e a := by
  induction h with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨act,found,ok⟩ := ih rest
      exact ⟨act,List.mem_cons_of_mem _ found,ok⟩

end FormLang.Stage2.HostedFile
