import FormLang.Stage2.LinuxPackBounds

/-! Route the admitted command to one of the five concrete loops. Count
zero jumps to the shared RET *before* width validation. Invalid indices are
still fatal, even at count zero. A guard failure reaches Linux exit(125)
with the complete input memory unchanged. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64
open HostPacking (Width)

inductive Loop where
  | pack1 | unpack1 | pack4 | unpack4 | words
  deriving Repr, DecidableEq

def Loop.first : Loop → Nat
  | .pack1 => 0x216
  | .unpack1 => 0x228
  | .pack4 => 0x238
  | .unpack4 => 0x248
  | .words => 0x24e

def Loop.done : Loop → Nat
  | .pack1 => 0x227
  | .unpack1 => 0x232
  | .pack4 => 0x247
  | .unpack4 => 0x24d
  | .words => 0x251

def Loop.pc (l : Loop) (remaining : Nat) := if remaining = 0 then l.done else l.first

theorem Loop.ret (l : Loop) : fetch (some code) l.done = some (.ret,1) := by cases l <;> rfl

def Loop.input : Loop → Nat
  | .unpack1 => 1
  | .unpack4 => 4
  | _ => 8

def Loop.output : Loop → Nat
  | .pack1 => 1
  | .pack4 => 4
  | _ => 8

theorem Loop.widths (l : Loop) : Width l.input ∧ Width l.output := by cases l <;> decide

def Request.loop (q : Request) : Loop :=
  if q.width = 8 then .words
  else if q.width = 4 then match q.dir with | .pack => .pack4 | .unpack => .unpack4
  else match q.dir with | .pack => .pack1 | .unpack => .unpack1

def Request.Valid (q : Request) : Prop := q.Bounds ∧ (q.count = 0 ∨ Width q.width)

def Request.start (q : Request) : Nat := if q.count = 0 then 0x251 else q.loop.first

private def route (q : Request) : Nat :=
  if q.count = 0 then 0x251 else if Width q.width then q.loop.first else 0x16d

private theorem Ready.flags {x q} (r : Ready q x) (a b) : Ready q (LinuxPack.flags x a b) :=
  ⟨r.src,r.dst,r.count,r.width,r.cmd,r.df⟩

private theorem select_direction {x q} (r : Ready q x) (pc : Nat) (rel : Int)
    (f : code.lookup pc = some (.cmpI 32 2 6,3)) (g : code.lookup (pc+3) = some (.jcc .eq rel,2))
    (dst : (match q.dir with | .pack => pc+5 | .unpack => target (pc+3+2) rel) = q.loop.first) :
    Steps pc x q.loop.first (flags x q.dir.id 6) := by
  apply cmpI x pc 32 2 6 3 .eq rel 2 q.dir.id _ f g r.cmd (by cases q.dir <;> decide)
  rw [← dst]
  cases q.dir <;> rfl

private theorem select_width {q x} (r : Ready q x) (bound : q.width < 2^64) :
    ∃ y, Steps 0x1fb x (if Width q.width then q.loop.first else 0x16d) y ∧
      Dry x y ∧ Ready q y := by
  let a := flags x q.width 8
  let b := flags a q.width 4
  let c := flags b q.width 1
  have s := cmpI x 0x1fb 64 8 8 4 .eq 77 2 q.width
    (if q.width = 8 then 0x24e else 0x201) rfl rfl r.width bound
    (by simp only [taken,flags,decide_eq_true_eq]; rfl)
  have da : Dry x a := .flags ..
  have ra : Ready q a := r.flags ..
  by_cases eight : q.width = 8
  · rw [ite_eq_left eight] at s
    rw [ite_eq_left (show Width q.width from Or.inr (Or.inr eight))]
    refine ⟨a,?_,da,ra⟩
    rw [Request.loop,ite_eq_left eight]; exact s
  rw [ite_eq_right eight] at s
  have t := cmpI a 0x201 64 8 4 4 .eq 44 2 q.width
    (if q.width = 4 then 0x233 else 0x207) rfl rfl ra.width bound
    (by simp only [taken,flags,decide_eq_true_eq]; rfl)
  have db : Dry x b := da.trans (.flags ..)
  have rb : Ready q b := ra.flags ..
  by_cases four : q.width = 4
  · rw [ite_eq_left four] at t
    rw [ite_eq_left (show Width q.width from Or.inr (Or.inl four))]
    have u := select_direction rb 0x233 16 rfl rfl (by
      rw [Request.loop,ite_eq_right eight,ite_eq_left four]; cases q.dir <;> rfl)
    exact ⟨_,s.trans (t.trans u),db.trans (.flags ..),rb.flags ..⟩
  rw [ite_eq_right four] at t
  have u := cmpI b 0x207 64 8 1 4 .ne (-164) 6 q.width
    (if q.width = 1 then 0x211 else 0x16d) rfl rfl rb.width bound
    (by by_cases e : q.width = 1 <;> simp [taken,flags,e] <;> rfl)
  have dc : Dry x c := db.trans (.flags ..)
  have rc : Ready q c := rb.flags ..
  by_cases byte : q.width = 1
  · rw [ite_eq_left byte] at u
    rw [ite_eq_left (show Width q.width from Or.inl byte)]
    have v := select_direction rc 0x211 18 rfl rfl (by
      rw [Request.loop,ite_eq_right eight,ite_eq_right four]; cases q.dir <;> rfl)
    exact ⟨_,s.trans (t.trans (u.trans v)),dc.trans (.flags ..),rc.flags ..⟩
  · rw [ite_eq_right byte] at u
    rw [ite_eq_right (show ¬Width q.width by simp [Width,eight,four,byte])]
    exact ⟨_,s.trans (t.trans u),dc,rc⟩

private theorem router {q x} (r : Ready q x) (bound : q.width < 2^64) :
    ∃ y, Steps 0x1f6 x (route q) y ∧ Dry x y ∧ Ready q y := by
  let a := flags x q.count 0
  have s : Steps 0x1f6 x 0x1f9 a := one (op := .test 1) (len := 3) rfl (by rw [tick,r.count])
  have t : Steps 0x1f9 a (if q.count = 0 then 0x251 else 0x1fb) a := by
    apply one (op := .jcc .eq 86) (len := 2) rfl
    rw [tick]; simp only [a,taken,flags,decide_eq_true_eq]; rfl
  unfold route
  by_cases zero : q.count = 0
  · rw [ite_eq_left zero] at t ⊢
    exact ⟨a,s.trans t,.flags ..,r.flags ..⟩
  · rw [ite_eq_right zero] at t ⊢
    obtain ⟨y,u,dry,regs⟩ := select_width (x := a) (r.flags ..) bound
    exact ⟨y,s.trans (t.trans u),(Dry.flags ..).trans dry,regs⟩

/-- No data-buffer access has occurred at this boundary. -/
theorem guard_pass {f q x} (h : Entry f q x) (ok : q.Valid) :
    ∃ y, Steps 0x180 x q.start y ∧ Dry x y ∧ Ready q y := by
  obtain ⟨_,s,d,r⟩ := prepare h ok.1
  obtain ⟨y,t,e,regs⟩ := router r h.cells.2.2.2
  have pc : route q = q.start := by
    rcases ok.2 with zero | width
    · simp [route,Request.start,zero]
    · simp [route,Request.start,width]
  rw [pc] at t
  exact ⟨y,s.trans t,d.trans e,regs⟩

theorem guard_reject {f q x} (h : Entry f q x) (bad : ¬q.Valid) :
    ∃ z, Rejects (some code) x z ∧ Dry x z := by
  suffices ∃ y, Steps 0x180 x 0x16d y ∧ Dry x y by
    obtain ⟨_,s,d⟩ := this
    obtain ⟨z,exit,stable,mem⟩ := exit125 s
    exact ⟨z,exit,d.trans ⟨stable,mem⟩⟩
  by_cases fits : q.Bounds
  · have nz : q.count ≠ 0 := fun zero => bad ⟨fits,.inl zero⟩
    have invalid : ¬Width q.width := fun width => bad ⟨fits,.inr width⟩
    obtain ⟨_,s,d,r⟩ := prepare h fits
    obtain ⟨_,t,e,_⟩ := router r h.cells.2.2.2
    rw [route,ite_eq_right nz,ite_eq_right invalid] at t
    exact ⟨_,s.trans t,d.trans e⟩
  · obtain ⟨_,g,_⟩ := dispatch_bounds h
    exact g.fail fits

theorem zero_count {f q x} (h : Entry f q x) (inside : q.Bounds) (zero : q.count = 0) :
    ∃ z, Returns (some code) x z ∧ Dry x z ∧ Ready q z := by
  obtain ⟨y,s,d,r⟩ := guard_pass h ⟨inside,.inl zero⟩
  rw [Request.start,ite_eq_left zero] at s
  exact ⟨y,⟨_,s,rfl⟩,d,r⟩

end FormLang.Stage2.LinuxPack
