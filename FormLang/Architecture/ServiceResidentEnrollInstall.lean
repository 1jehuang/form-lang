import FormLang.Architecture.ServiceResidentEnrollRows
import FormLang.Architecture.ServiceResidentEnrollMask
import FormLang.Architecture.ServiceResidentEnrollSend
import FormLang.Architecture.ServiceResidentEnrollStream

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- The machine carries the exact packed bank, not a fresh projection of
what the mask should have selected. The header slot here is still live. -/
structure Received (x : XSt) (p : Prime.S) (c : Core) (h : Header) (v : Core) : Prop where
  active : Active x p v
  pack : v.base = scatter (entered c h.enabled).base h.accounts
  selected : v.si = h.enabled
  frame : ∀ k, 0x11b400 ≤ k → (entered c h.enabled).base.m.mem k = c.base.m.mem k

variable {x : XSt} {p : Prime.S} {c : Core} {h : Header}

def overhead (h : Header) := 198 + 106*h.accounts.length

/-- Success ends at the five remaining register saves, failure at the
shared clear-and-return code. Both use the same consumed byte prefix. -/
theorem install (a : Frame x p {c with sp := 0x11af90, di := 0x11afcc})
    (sp : c.sp = 0x11b018) (bp : c.bp = x.r 5 % W64) (valid : h.Valid)
    (word : c.base.m.mem 0x11b408 = h.nonce) :
    Segment x p c 0x11e265 (payload h) (overhead h) 0x11e3f4 (Received x p c h) := by
  have start := mask (c := c) a sp bp valid.maskFits
  rw [ite_eq_right valid.enabled] at start
  rw [serial valid, List.append_assoc, show overhead h = 22+((96+106*h.accounts.length)+80)
    by unfold overhead; omega]
  apply start.then
  intro v info
  apply (rows valid info.1).then
  intro u bank
  have eq : u.base.m.mem 0x11b408 = h.nonce := by
    have ids := valid.ids.trans (initial _).symm
    rw [bank.2,scatter_frame v.base (below ids) _ (by decide),info.2.2 _ (by decide),word]
  apply (bank.1.toActive.send eq).map
  intro z e
  have enteredAt := info.2.1
  subst v
  exact ⟨e.1,e.2.1.trans bank.2,e.2.2.trans bank.1.mask,info.2.2⟩

/-- No READY is issued for an all-zero enabled mask. The six guard
instructions still save RBP, so returning must execute the matching reload. -/
theorem zero_mask {st d i j ok ys}
    (a : Frame x p {c with sp := 0x11af90, di := 0x11afcc})
    (sp : c.sp = 0x11b018) (bp : c.bp = x.r 5 % W64) (off : h.enabled = 0)
    (empty : h.accounts = []) (w : Traffic.Walk st i (payload h) j ok ys)
    (src : ServiceResident.Raw.Follows d c.rx ys) :
    Failed x p st d c 0x11e265 i j ys 24 := by
  have path := mask (m := 0) (c := c) a sp bp (by decide)
  rw [ite_eq_left rfl] at path
  have eq : payload h = Traffic.receive (putLE 2 0) := by simp [payload, off, empty]
  rw [eq] at w
  have done := path w src
  cases ok with
  | false => exact Failed.raise done (by decide)
  | true =>
    obtain ⟨v,f,b,_,_⟩ := done
    have last := restore b.text .epoch st d j false b.sp
    exact ⟨_,_,f.path.then last,b.toActive.back (q := .epoch) (by decide),f.monotone,
      by change 8*(j-i)+22+2 ≤ 8*(j-i)+24; omega, f.read,f.out⟩

#print axioms install
#print axioms zero_mask

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
