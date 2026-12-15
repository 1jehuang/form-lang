import FormLang.Architecture.ServicePilotOnly
import FormLang.Architecture.ServicePilotReturn

/-! The successful path of the native fixture's `enter_guest`, starting with
the SysV arguments and return word still in place. Project the six PUSHes and
three absolute stores to successful, uninterrupted identity word accesses.
As in `ServicePilotFrame.build`, scratch registers, flags and translation
side effects are not modeled. `before` anticipates the final two stores so
the existing frame and resume proofs can start with the published record.
`commute` relates this projection to the fixture's actual store order. -/
namespace FormLang.Architecture.ServicePilotCallerFrame
open Backend.X64 ServicePilotFrame
open ServicePilotEnter (code bytes imm)
open ServicePilotReturn (order)
open ServicePilotReset (suspended)

/-- PUSHes in reverse POP order, then MOV [abs], RSP and the two MOV [abs],
imm32 sites. The four-byte prefixes include the ModRM and SIB bytes. -/
theorem linked {b : ByteArray} (ok : ServicePilotEnter.check b) :
    let c := code b
    encodeAll (order.reverse.map .push) = .ok (c.extract (0x432-0x40f) (0x43c-0x40f)) ∧
    imm c 0x43c = 0x25248948 ∧ imm c 0x440 = 0x117010 ∧
    imm c 0x4e4 = 0x2504c748 ∧ imm c 0x4e8 = 0x109028 ∧ imm c 0x4ec = 3 ∧
    imm c 0x4f0 = 0x2504c748 ∧ imm c 0x4f4 = 0x109000 ∧ imm c 0x4f8 = BootPair.token false := by
  have p := ServicePilotEnter.publish ok
  refine ⟨?_, ?_, (ServicePilotEnter.operands ok).1, ?_, p.1, p.2.1, ?_, p.2.2.1, p.2.2.2.1⟩
  all_goals rw [show code b = bytes from beq_iff_eq.mp ok]
  · let enc : ByteArray := ⟨#[0x55,0x53,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57]⟩
    exact (show encodeAll (order.reverse.map .push) = .ok enc from rfl).trans
      (congrArg Except.ok (by unfold enc; decide +kernel))
  all_goals decide +kernel

private def push (r : Nat) (x : XSt) : XSt :=
  let p := x.r RSP - 8
  (x.set RSP p).setM p (x.r r)

/-- `foldr` executes the last register in POP order first (RBP). -/
def prologue (c : ByteArray) (x : XSt) : XSt :=
  let y := order.foldr push x
  y.setM (imm c 0x440) (y.r RSP)

def publish (c : ByteArray) (x : XSt) : XSt :=
  (x.setM (imm c 0x4e8) (imm c 0x4ec)).setM (imm c 0x4f4) (imm c 0x4f8)

def before (x : XSt) : XSt := publish bytes (prologue bytes x)

structure Stack (x : XSt) : Prop where
  room : 0x117020 + 64 ≤ x.r RSP - 48
  limit : x.r RSP + 8 ≤ 0x11b020
  align : x.r RSP % 16 = 8

structure Saved (x : XSt) : Prop where
  sp : suspended (before x) = x.r RSP - 48
  room : 0x117020 + 64 ≤ suspended (before x)
  limit : suspended (before x) + 56 ≤ 0x11b020
  align : suspended (before x) % 16 = 8
  regs : ∀ k (hk : k < order.length), (before x).m.mem (suspended (before x)+8*k) = x.r order[k]
  ra : (before x).m.mem (suspended (before x)+48) = x.m.mem (x.r RSP)
  args : ∀ r, r ≠ RSP → (before x).r r = x.r r
  above : ∀ a, x.r RSP ≤ a → (before x).m.mem a = x.m.mem a
  controller : ∀ a, 0x11b020 ≤ a → (before x).m.mem a = x.m.mem a
  below : ∀ a, a ≤ 0x117000 → a ≠ 0x109028 → a ≠ 0x109000 → (before x).m.mem a = x.m.mem a
  counter : (before x).m.mem 0x117018 = x.m.mem 0x117018
  vector : (before x).m.mem 0x117000 = x.m.mem 0x117000
  peer : (before x).m.mem (BootPair.token false + 16) = x.m.mem (BootPair.token false + 16)
  loaded : ∀ {b}, ServicePilotOnly.Loaded b x → ServicePilotOnly.Loaded b (before x)
  budget : (before x).m.mem 0x109028 = 3
  token : (before x).m.mem 0x109000 = BootPair.token false

private theorem pushes (x : XSt) (rs : List Nat) (good : ∀ r ∈ rs, r ≠ RSP)
    (room : 8*rs.length ≤ x.r RSP) :
    let y := rs.foldr push x
    y.r RSP = x.r RSP - 8*rs.length ∧
    (∀ r, r ≠ RSP → y.r r = x.r r) ∧
    (∀ k (hk : k < rs.length), y.m.mem (y.r RSP+8*k) = x.r rs[k]) ∧
    (∀ a, a < y.r RSP ∨ x.r RSP ≤ a → y.m.mem a = x.m.mem a) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons] at room
    obtain ⟨sp,args,slots,keep⟩ := ih (fun q h => good q (by simp [h])) (by omega)
    let t := rs.foldr push x
    have ptr : t.r RSP = x.r RSP - 8*rs.length := sp
    have hr := args r (good r (by simp))
    simp only [List.foldr_cons, push, setM_r, set_r, ite_true, setM_mem, set_mem]
    refine ⟨by rw [sp, List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro q hq
      rw [ite_eq_right hq, args q hq]
    · intro k hk
      cases k with
      | zero => simp [X86.upd, hr]
      | succ k =>
        have addr : t.r RSP - 8 + 8*(k+1) = t.r RSP + 8*k := by omega
        rw [X86.upd, ite_eq_right (by omega), addr, List.getElem_cons_succ]
        exact slots k (by simpa using hk)
    · intro a ha
      rw [X86.upd, ite_eq_right (by omega), keep a (by omega)]

private theorem publish_eq {b : ByteArray} (ok : ServicePilotEnter.check b) (x : XSt) :
    publish (code b) x = (x.setM 0x109028 3).setM 0x109000 (BootPair.token false) := by
  obtain ⟨-, -, -, -, a, n, -, t, v⟩ := linked ok
  rw [publish, a, n, t, v]

private theorem loaded_of {x y : XSt}
    (below : ∀ a, a ≤ 0x117000 → a ≠ 0x109028 → a ≠ 0x109000 → y.m.mem a = x.m.mem a)
    {b : ByteArray} (l : ServicePilotOnly.Loaded b x) : ServicePilotOnly.Loaded b y := by
  refine ⟨?_, (below _ (by decide) (by decide) (by decide)).trans l.2⟩
  intro a cell
  have := ServicePilotTableRun.cell_range cell
  exact (below a (by omega) (by omega) (by omega)).trans (l.1 a cell)

theorem saves {b : ByteArray} {x : XSt} (ok : ServicePilotEnter.check b) (s : Stack x) :
    Saved x := by
  let y := order.foldr push x
  have len : order.length = 6 := rfl
  obtain ⟨room,limit,align⟩ := s
  obtain ⟨ptr,args,slots,keep⟩ := pushes x order (by decide) (by omega)
  have sp : y.r RSP = x.r RSP - 48 := ptr
  have writes : before x = ((y.setM 0x117010 (y.r RSP)).setM 0x109028 3).setM
      0x109000 (BootPair.token false) := by
    rw [before, ← show code b = bytes from beq_iff_eq.mp ok, publish_eq ok, prologue,
      (linked ok).2.2.1]
  have pos : suspended (before x) = y.r RSP := by
    rw [suspended, writes]; rfl
  have same (a : Nat) (p : a ≠ 0x117010) (n : a ≠ 0x109028) (t : a ≠ 0x109000) :
      (before x).m.mem a = y.m.mem a := by
    simp only [writes, setM_mem, X86.upd, p, n, t, ite_false]
  have below (a : Nat) (lo : a ≤ 0x117000) (n : a ≠ 0x109028) (t : a ≠ 0x109000) :
      (before x).m.mem a = x.m.mem a :=
    (same a (by omega) n t).trans (keep a (.inl (by omega)))
  have above (a : Nat) (hi : y.r RSP ≤ a) : (before x).m.mem a = y.m.mem a :=
    same a (by omega) (by omega) (by omega)
  have top (a : Nat) (hi : x.r RSP ≤ a) : (before x).m.mem a = x.m.mem a :=
    (above a (by omega)).trans (keep a (.inr hi))
  refine ⟨pos.trans sp, by rw [pos, sp]; exact room, by rw [pos, sp]; omega,
    by rw [pos, sp]; omega, ?_, ?_, ?_, top, fun a lo => top a (by omega),
    below, (same _ (by decide) (by decide) (by decide)).trans (keep _ (.inl (by omega))),
    below _ (by decide) (by decide) (by decide), below _ (by decide) (by decide) (by decide),
    fun l => loaded_of below l, by rw [writes]; rfl, by rw [writes]; rfl⟩
  · intro k hk
    rw [pos, above _ (Nat.le_add_right _ _)]
    exact slots k hk
  · rw [pos, sp, Nat.sub_add_cancel (by omega)]
    exact top _ (Nat.le_refl _)
  · intro r hr
    rw [writes]; exact args r hr

/-- At any address the frame builder consults at most the old word at that
address and the payload source words, never unrelated job metadata. -/
private theorem build_reads {x y : XSt} {q : Request} {a : Nat}
    (same : x.m.mem a = y.m.mem a)
    (src : ∀ j, j < q.count → x.m.mem (8*q.source+8*j) = y.m.mem (8*q.source+8*j)) :
    (build x q).m.mem a = (build y q).m.mem a := by
  simp only [build, X86.upd]
  repeat' refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact ite_congr rfl (fun h => src _ h.2.2) (fun _ => same)

/-- A store in the gap between the payload and frame commutes with `build`
when any nonempty copy reads from the controller's device arena. -/
private theorem build_setM (x : XSt) (q : Request) (small : q.count ≤ 256)
    (origin : q.count = 0 ∨ ∃ base, DeviceAt base ∧ q.source = arena base)
    (a v : Nat) (lo : 0x107800 ≤ a) (hi : a < 0x10cf50) :
    build (x.setM a v) q = (build x q).setM a v := by
  have eq : (build (x.setM a v) q).m.mem = ((build x q).setM a v).m.mem := by
    funext p
    rw [setM_mem, X86.upd]
    split
    · subst p
      rw [ServicePilotRecordLink.build_frame _ q small _ (.inr (.inl ⟨lo,hi⟩))]
      simp [X86.upd]
    · next ne =>
      apply build_reads (by rw [setM_mem, X86.upd, ite_eq_right ne])
      intro j hj
      rcases origin with zero | ⟨base, device, src⟩
      · omega
      · rw [src, setM_mem, X86.upd]
        have := (device.bounds j (by omega)).2.1
        exact ite_eq_right (by omega)
  exact congrArg (fun m => {x with m := {x.m with mem := m}}) eq

/-- The fixture publishes after the copy and frame writes. Neither store
aliases a source word, a payload destination or a saved-frame slot. -/
theorem commute {b : ByteArray} (ok : ServicePilotEnter.check b) (x : XSt) (q : Request)
    (small : q.count ≤ 256)
    (origin : q.count = 0 ∨ ∃ base, DeviceAt base ∧ q.source = arena base) :
    build (before x) q = publish (code b) (build (prologue (code b) x) q) := by
  rw [before, ← show code b = bytes from beq_iff_eq.mp ok, publish_eq ok, publish_eq ok,
    build_setM _ q small origin _ _ (by decide) (by decide),
    build_setM _ q small origin _ _ (by decide) (by decide)]

end FormLang.Architecture.ServicePilotCallerFrame
