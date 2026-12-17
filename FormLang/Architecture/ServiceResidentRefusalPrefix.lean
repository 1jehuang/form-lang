import FormLang.Architecture.ServiceResidentRefusalReach
import FormLang.Architecture.ServiceResidentRefusalSendCut
import FormLang.Architecture.ServiceResidentRefusalAckCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
variable {origin v ie st d i r out n z}

private theorem tx_prefix {j ok ops t k left} (tx : Transmit.Outcome v st i out j ok ops t)
    (le : k ≤ Transmit.bill st i j ok ops.length) :
    Reached origin v ie st d i r out k left := by
  obtain ⟨u,pre,_⟩ := tx.path.cut le
  exact ⟨_,_,send_cut tx pre origin ie d r left⟩

private theorem duplex {j ops t l p pass k left}
    (tx : Transmit.Outcome v st i out j true ops t)
    (rx : Echo.Outcome (Transmit.machine t) st d t.reads r t.sent l p pass n z)
    (le : k ≤ Transmit.bill st i j true ops.length + n) :
    Reached origin v ie st d i r out k left := by
  by_cases early : k ≤ Transmit.bill st i j true ops.length
  · exact tx_prefix tx early
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
  obtain ⟨u,pre,_⟩ := rx.path.cut (Nat.le_of_add_le_add_left le)
  exact ⟨_,_,ack_cut tx rx pre origin ie left⟩

/-- Cut first on the send, then on ACK (when present), then on the
actual failure return. No clock step belongs to two subtraces. -/
theorem Exchange.reached (a : Exchange origin v st d i r out n z) (arm : Armed origin v)
    (ie : Bool) (k : Nat) (le : k ≤ n) : Reached origin v ie st d i r out k (n-k) := by
  cases a with
  | accepted tx rx => exact duplex tx rx le
  | @short j ops t w tx recovery =>
    by_cases early : k ≤ Transmit.bill st i j false ops.length
    · exact tx_prefix tx early
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    have p := send_cut tx tx.path origin ie d r 20534
    have pc : t.pc = 0x11e77c := tx.pc
    simp only [send,pc,ite_true] at p
    rw [Nat.add_sub_add_left]
    exact recovery.reached p (arm.tx tx.path).code k (Nat.le_of_add_le_add_left le)
  | @refused j ops t l p m u w tx rx recovery =>
    by_cases early : k ≤ Transmit.bill st i j true ops.length + m
    · exact duplex tx rx early
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
    have q := ack_cut tx rx rx.path origin ie 20534
    have pc : u.pc = 0x11e77c := rx.pc
    simp only [ack,pc,ite_true] at q
    rw [Nat.add_sub_add_left]
    exact recovery.reached q ((arm.tx tx.path).rx rx).code k (Nat.le_of_add_le_add_left le)

/-- Invert any actual cut, even if later samples will cause a refusal.
The original suffix resumes from that very state, including partial wipes. -/
theorem Exchange.cut (a : Exchange origin v st d i r out n z) (arm : Armed origin v)
    {irq k b} (path : run origin ie st d irq k (start v i r out) = some b) :
    k ≤ n ∧ (Terminal b ↔ k = n) ∧ (∃ y, Cut origin v ie st d i r out k (n-k) b y) ∧
      run origin ie st d irq (n-k) b = some z := by
  obtain ⟨h,stop⟩ := a.execute ie irq
  obtain ⟨le,term,resume⟩ := first h stop k
  have hk := le.mp (by rw [path]; exact nofun)
  obtain ⟨c,y,p⟩ := a.reached arm ie k hk
  cases Option.some.inj (path.symm.trans (p.run_at irq))
  refine ⟨hk,⟨fun t => term.mp ⟨_,path,t⟩,?_⟩,⟨_,p⟩,resume _ path⟩
  rintro rfl
  cases Option.some.inj (path.symm.trans h)
  exact stop

#print axioms Exchange.reached
#print axioms Exchange.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
