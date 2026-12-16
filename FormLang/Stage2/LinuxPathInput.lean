import FormLang.Stage2.LinuxPathSites

/-! `entry_stat` and `open_read` from the actual input path pack. The
mode selects both no-follow bits. No post-stat frame is required unless
the status, type, size and span guards actually reach openat. -/
namespace FormLang.Stage2.LinuxPath
open Backend.X64 (XSt)
open Artifact (Bytes)
open LinuxPack (Layout)
open LinuxPort (addr)
open LinuxMetadata (Cursor Ran Input Reader Request ReadStart ReadOpen window)
open HostPath (Memory Parts)

def readRequest (m : Memory) : Request := ⟨m 50000 == 1,m 50002,m 50003,m 50004⟩

def InputFrame (l : Layout) (v : Cursor) (p : Input) (q : Request) : Prop :=
  ∀ t span, Ran v (.input q.follow) p.path.reply t →
    window q t.value (p.path.fields t) = some span →
    ∀ i, 51000 ≤ i → i < 52000 → StatQuiet (l.phys (addr i)) v (.input q.follow) p.path

def InputSites (l : Layout) (v : Cursor) (p : Input) (q : Request) (bs : Bytes)
    (missing : Bool) (next : Option Reader) : Prop :=
  ∃ t, Ran v (.input q.follow) p.path.reply t ∧
    PathCall l v (.input q.follow) p.path.reply t 51000 bs ∧
    missing = (t.value == 18446744073709551614) ∧
    match window q t.value (p.path.fields t) with
    | none => next = none
    | some span => ReadOpen p q (p.path.next t) (p.path.fields t) span next ∧
        ∃ g, PathCall l (p.path.next t) (.openRead q.follow) p.opened g 51000 bs

variable {file bs : Bytes} {l : Layout} {f : Nat} {x z : XSt} {s : Parts}
  {p : Input} {v : Cursor} {q : Request} {missing : Bool} {next : Option Reader}

theorem ReadPack.valid (h : ReadPack file l f x s z) : (readRequest (ram l x)).valid = true :=
  decide_eq_true (HostPath.request_exact.mp h.accepted).1.2.2

theorem input_sites (valid : q.valid = true) (path : CString l v.x (addr 51000) bs)
    (short : bs.length < 4096) (apart : Apart l v.frame 51000 52000)
    (os : InputFrame l v p q) (start : ReadStart v p q missing next) :
    InputSites l v p q bs missing next := by
  rw [ReadStart,ite_eq_left valid] at start
  obtain ⟨t,ran,bit,branch⟩ := start
  have last : addr 51000 + bs.length < addr 52000 := by unfold addr; omega
  refine ⟨t,ran,path_call ran rfl apart (by decide) last path,bit,?_⟩
  split at branch
  · rename_i rejected; rw [rejected]; exact branch
  · rename_i span ok
    rw [ok]
    have frame := os t span ran ok
    have kept : Keeps l v.x (p.path.next t).x 51000 52000 :=
      fun i left right => stat_keeps ran (frame i left right)
    have after : Apart l (p.path.next t).frame 51000 52000 := by
      rw [stat_frame]; exact fun i left right => (frame i left right).1.after
    refine ⟨branch,?_⟩
    obtain ⟨g,opened,_⟩ := branch
    exact ⟨g,path_call opened rfl after (by decide) last (path.keep kept (by decide) last)⟩

/-- Directly usable on `InputTrace`'s first conjunct, including missing
input and failed opens. Only the syscall's local physical frame is external. -/
theorem ReadPack.calls (h : ReadPack file l f x s z)
    (os : InputFrame l h.cursor p (readRequest (ram l x)))
    (start : ReadStart h.cursor p (readRequest (ram l x)) missing next) :
    InputSites l h.cursor p (readRequest (ram l x)) s.raw missing next :=
  input_sites h.valid h.input (HostPath.request_exact.mp h.accepted).2.window.2.1
    (h.path.launch.bank.apart (by decide)) os start

theorem InputSites.opened {a : Reader} (h : InputSites l v p q bs missing (some a)) :
    ∃ t g, PathCall l v (.input q.follow) p.path.reply t 51000 bs ∧
      PathCall l (p.path.next t) (.openRead q.follow) p.opened g 51000 bs := by
  obtain ⟨t,_,stat,_,branch⟩ := h
  split at branch
  · contradiction
  · obtain ⟨g,opened⟩ := branch.2; exact ⟨t,g,stat,opened⟩

/-- Compose directly from the accepted ABI words, without assuming a
successful lookup or even the existence of a file at that byte string. -/
theorem read_sites (seed : LinuxSeed.verify file = true) (ok : HostPath.request (ram l x) = some s)
    (read : ram l x 50000 ≤ 2) (launch : Launch l f x)
    (maps : PackAccess l x 51000 (ram l x 50001) (s.raw.length+1))
    (os : ∀ z (h : ReadPack file l f x s z), InputFrame l h.cursor p (readRequest (ram l x))) :
    ∃ (z : XSt) (h : ReadPack file l f x s z), ∃ missing next,
      ReadStart h.cursor p (readRequest (ram l x)) missing next ∧
      InputSites l h.cursor p (readRequest (ram l x)) s.raw missing next := by
  obtain ⟨z,h⟩ := read_run seed ok read launch maps
  obtain ⟨bit,result,start⟩ := LinuxMetadata.readStart_run h.cursor p (readRequest (ram l x))
  exact ⟨z,h,bit,result,start,h.calls (os z h) start⟩

end FormLang.Stage2.LinuxPath
