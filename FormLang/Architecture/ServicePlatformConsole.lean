import FormLang.Architecture.ServicePlatformQueue

/-! The two decoded result rows and the monitored DONE suffix use one LSR
stream. Match the queue, not physical delivery, baud rate, or wall time. -/
namespace FormLang.Architecture.ServicePlatformConsole
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePortLog ServicePlatformUart ServicePlatformQueue ServiceFinish BootSerialReturn

variable {b : ByteArray} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- A bounded-ready stream gives the same read count in the decoded x86
row and in the port device's byte monitor. No guessed latency per byte. -/
theorem lane_cursor {i} (ok : ServiceCapstone.check b = some uart)
    (w : Within B lsr) (l : ServiceRun.Lane b i B lsr) :
    cursor lsr B 0 (writes l.t.log) = some l.t.reads := by
  have cert := (ServiceCertificate.gate (ServicePolicy.admission_iff.mp
    (ServiceCapstone.accepted ok).1).1).2
  apply read_cursor cert l.incoming l.metadata l.serial l.pc (fun n => ServiceFinish.poll lsr n B)
  intro n j first
  obtain ⟨k,eq,hit,prior⟩ := first
  obtain ⟨i,small,found⟩ := w n
  have le : k ≤ i := Nat.le_of_not_gt (fun lt => prior i lt found)
  exact poll_some_iff.mpr ⟨k,Nat.lt_of_le_of_lt le small,eq,hit,prior⟩

def rows (p : ServiceRun.Pair b B lsr) := writes p.a.t.log ++ writes p.d.t.log

theorem rows_cursor (ok : ServiceCapstone.check b = some uart) (w : Within B lsr)
    (p : ServiceRun.Pair b B lsr) :
    cursor lsr B 0 (rows p) = some (p.a.t.reads + p.d.t.reads) := by
  have shifted : Within B (fun n => lsr (p.a.t.reads + n)) := by
    intro n
    simpa only [Nat.add_assoc] using w (p.a.t.reads + n)
  rw [rows,ServicePlatformQueue.append,lane_cursor ok w]
  have second := shift lsr B p.a.t.reads 0 (writes p.d.t.log)
  rw [lane_cursor ok shifted p.d] at second
  exact second

/-- Include the actual two logs. Only the last 15 bytes use the terminal
monitor. Its starting cursor is derived from the first 104 writes. -/
def stream (p : ServiceRun.Pair b B lsr) := rows p ++ Receipt.banner true

theorem correspondence (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (w : Within B lsr) (p : ServiceRun.Pair b B lsr) :
    observe p = (cursor lsr B 0 (stream p)).map (fun j => (uart,33,j)) := by
  obtain ⟨last,out,runs⟩ := attempts_exist lsr B (p.a.t.reads + p.d.t.reads) [] (Receipt.banner true)
  rw [(done_exact ok exit p runs).1,stream,ServicePlatformQueue.append,rows_cursor ok w p]
  simp only [Option.bind_some,(exact_cursor runs).1]

private theorem bounds {bs : Receipt.Bytes} {n j : Nat} (read : cursor lsr B n bs = some j) :
    n + bs.length ≤ j ∧ j ≤ n + bs.length*B := by
  induction bs generalizing n with
  | nil => simp [cursor] at read; simp [read]
  | cons c bs ih =>
    rw [cursor,List.foldlM_cons] at read
    cases h : ServiceFinish.poll lsr n B with
    | none => rw [h] at read; contradiction
    | some m =>
      rw [h] at read
      have tail := ih (n := m) read
      obtain ⟨k,small,eq,_⟩ := poll_some_iff.mp h
      rw [List.length_cons,Nat.succ_mul]; omega

/-- Even without readiness, any matched queue attempt releases exactly on
completion with status 33. In particular a timeout in either row or in DONE
cannot release a stale or partial result, whatever status is supplied. -/
theorem release_iff (p : ServiceRun.Pair staged B lsr) {last out}
    (runs : Attempts lsr B 0 [] (stream p) last out) (status : Nat) (a d : Option UInt8) :
    ServiceCertificate.released staged status (out.map UInt8.ofNat) = some (a,d) ↔
      last.isSome ∧ status = 33 ∧ a = some 42 ∧ d = some 255 := by
  have eq : stream p = wire := paired admission staged_exit p
  cases last with
  | none => simp [prefix_refused runs eq status]
  | some j => rw [complete runs,eq,ServicePlatformRun.release]; simp

/-- At least one matching sequence exists, and all such device choices give
one cursor and one queue. The bounds count LSR reads, not instructions. -/
structure Console (p : ServiceRun.Pair staged B lsr) (j : Nat) : Prop where
  observed : observe p = some (wire,33,j)
  reads : 119 ≤ j ∧ j ≤ 119*B
  possible : Attempts lsr B 0 [] (stream p) (some j) (wire.map UInt8.toNat)
  every : ∀ {last out}, Attempts lsr B 0 [] (stream p) last out →
    last = some j ∧ out = wire.map UInt8.toNat ∧
    ServiceCertificate.released staged 33 (out.map UInt8.ofNat) = some (some 42,some 255)

theorem console (p : ServiceRun.Pair staged B lsr) (w : Within B lsr) : ∃ j, Console p j := by
  obtain ⟨j,obs,_⟩ := ServiceFinish.result admission staged_exit w p
  have eq : stream p = wire := paired admission staged_exit p
  have read : cursor lsr B 0 (stream p) = some j := by
    rw [correspondence admission staged_exit w] at obs
    cases h : cursor lsr B 0 (stream p) <;> rw [h] at obs <;> simp_all only [Option.map_none,
      Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and,reduceCtorEq]
  have all {last out} (runs : Attempts lsr B 0 [] (stream p) last out) :
      last = some j ∧ out = wire.map UInt8.toNat := by
    obtain ⟨c,e⟩ := exact_cursor runs
    rw [read] at c
    rw [← c,eq] at e
    exact ⟨c.symm,e⟩
  refine ⟨j,obs,?_,?_,?_⟩
  · have size : (stream p).length = 119 := by rw [eq]; exact Receipt.wire_length _ _
    simpa only [size,Nat.zero_add] using bounds read
  · obtain ⟨last,out,runs⟩ := attempts_exist lsr B 0 [] (stream p)
    obtain ⟨rfl,rfl⟩ := all runs
    exact runs
  · intro last out runs
    obtain ⟨c,e⟩ := all runs
    exact ⟨c,e,(release_iff p runs 33 _ _).mpr ⟨by rw [c]; rfl,rfl,rfl,rfl⟩⟩

private theorem wire_cursor {p : ServiceRun.Pair staged B lsr} {j : Nat} (c : Console p j) :
    cursor lsr B 0 wire = some j := by
  rw [← show stream p = wire from paired admission staged_exit p]
  exact (exact_cursor c.possible).1

/-- The cursor of a completed console depends only on the readiness bits,
not on the pair, the rest of each status word or the successful poll bound. -/
theorem cursor_unique {C : Nat} {other : Nat → Nat} {j k : Nat}
    {p : ServiceRun.Pair staged B lsr} {q : ServiceRun.Pair staged C other}
    (a : Console p j) (d : Console q k) (same : ∀ i, thre (lsr i) ↔ thre (other i)) : j = k :=
  same_ready same (wire_cursor a) (wire_cursor d)

/-- One post-DMA handoff, one pair of restored guests, and one shared
serial queue contract. Neither actual hardware nor firmware is postulated
correct by this theorem. The counter is not a physical deadline. -/
theorem execute {initial ram : BootByteWalk.Bytes} (h : ServicePlatform.Handoff initial ram)
    {s : ServiceModeSwitch.Input} (ready : ServiceModeSwitch.Ready s)
    (scratch : Sys.X86Trap.St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (w : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (j : Nat),
      ServicePlatformRun.Result ram s scratch gf retire p ∧ Console p j := by
  obtain ⟨p,res⟩ := ServicePlatformRun.execute h ready scratch gf retire w
  obtain ⟨j,io⟩ := console p w
  exact ⟨p,j,res,io⟩

/-- Choose one read count before choosing any machine inputs. For each
admissible handoff there is a linked pair, and every such completed voluntary
pair satisfies both contracts at that count. This does not turn the separate
timer projection or arbitrary interrupted prefixes into `ServiceRun.Pair`. -/
theorem all_runs (w : Within B lsr) :
    ∃ j, cursor lsr B 0 wire = some j ∧
      ∀ {initial ram : BootByteWalk.Bytes} {s : ServiceModeSwitch.Input},
        ServicePlatform.Handoff initial ram → ServiceModeSwitch.Ready s →
        ∀ (scratch : Sys.X86Trap.St) (gf : Nat → Nat) (retire : BootInterrupt.Hook),
          (∃ p : ServiceRun.Pair staged B lsr, ServiceLoaderTrace.Entries p ram scratch gf retire ∧
            p.a.guest.gf = gf ∧ p.d.guest.gf = gf) ∧
          ∀ p : ServiceRun.Pair staged B lsr, ServiceLoaderTrace.Entries p ram scratch gf retire →
            (p.a.guest.gf = gf ∧ p.d.guest.gf = gf) →
            ServicePlatformRun.Result ram s scratch gf retire p ∧ Console p j := by
  obtain ⟨p,_⟩ := ServiceRun.construct admission staged_exit id w
  obtain ⟨j,c⟩ := console p w
  refine ⟨j,wire_cursor c,?_⟩
  intro initial ram s h ready scratch gf retire
  obtain ⟨q,r⟩ := ServicePlatformRun.execute h ready scratch gf retire w
  refine ⟨⟨q,r.trace.entries,r.trace.flags⟩,?_⟩
  intro t entries flags
  obtain ⟨k,d⟩ := console t w
  have eq := cursor_unique c d (fun _ => Iff.rfl)
  subst k
  exact ⟨ServicePlatformRun.every h ready w entries flags,d⟩

end FormLang.Architecture.ServicePlatformConsole
