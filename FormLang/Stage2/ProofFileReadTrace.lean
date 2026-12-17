import FormLang.Stage2.ProofFileReadTraceLive

/-!
# Slot 20: reached Linux input operations and bytes at RET

No OS honesty, stable-file, or success premise is needed for the trace.
On success the kernel reply window of the *read* occurrence agrees with
what the service returned. A successful close here means RAX was zero,
not a theorem about the lifetime of an external descriptor.
-/
namespace FormLang.Stage2.ProofGate.FileSlot
open Artifact (Bytes codes)
open HostPort HostedFile
open HostPath (Parts cells)
open LinuxExec (State)
open LinuxPort (addr)

structure ReadTrace (seed : Bytes) (w : Window) (x : State) (m : Mem) (rd : ReadReplies)
    (es : List Event) (y : State) (a : Parts) : Prop where
  request : HostPath.request m = some a
  mode : m 50000 = 1 ∨ m 50000 = 2
  order : es.filterMap Read.packet = Read.schedule m rd
  noMutation : es.filterMap Journal.packet = []
  physical : ∀ ⦃i p⦄, (Read.schedule m rd)[i]? = some p →
    ∃ u reply, ReadAt seed w x es y a i p u reply
  report : HostedFile.report (mem w y) = readReport m rd
  unpack : mem w y 50005 = 1 → data w y m = HostPacking.unpack (m 50004)
    (bytes rd.input.words 10000000 rd.entry.fields.size) (Read.count (input m) rd)

variable {seed : Bytes} {w : Window} {x y u reply : State} {m : Mem} {rd : ReadReplies}
  {wr : WriteReplies} {s : St} {es : List Event} {a : Parts}

theorem Native.readTrace (run : Native seed w x m rd wr s es y) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) : ReadTrace seed w x m rd es y a := by
  have lo := (HostPath.request_exact.mp req).1.1
  refine ⟨req,by omega,Read.order run.post req reading,Read.noMutation run.post req reading,
    fun _ _ hit => run.readAt req reading hit,?_,?_⟩
  · rw [run.report,HostedFile.result,req]
    exact ite_eq_left reading
  · intro yes
    have pass := run.pass.symm.trans yes
    rw [run.read_data reading yes]
    obtain ⟨_,_,_,_,rfl,_,entry,_,_,post⟩ := run.post.readCut _ req reading
    have count := post.count_eq pass
    rw [entry.width,entry.count] at count
    rw [count]
    exact run.post.cells reading pass

/-- The caller limit is not the count placed in RDX. A zero-size entry
still causes a one-byte read. -/
theorem ReadAt.probe_args (h : ReadAt seed w x es y a 3 (Read.probe rd) u reply) :
    (Raw.args u).number = 0 ∧ (Raw.args u).arg1 = rd.openRead.rc ∧
    (Raw.args u).arg2 = addr 10000000 ∧ (Raw.args u).arg3 = rd.entry.fields.size+1 ∧
    (reply.reg .rax).toNat = rd.input.rc := by
  have nr : (Raw.args u).number = 0 := h.number
  have args := h.args
  simp only [Read.used,nr,Read.probe,List.cons.injEq,and_true] at args
  exact ⟨nr,args.1,args.2.1,args.2.2,h.rc⟩

/-- Even if close fails, a bounded read return selects the observed
prefix in the real translated kernel window. -/
theorem ReadAt.readback (h : ReadAt seed w x es y a 3 (Read.probe rd) u reply)
    (cap : rd.entry.fields.size ≤ 8388608) (fit : rd.input.rc ≤ rd.entry.fields.size+1) :
    bytes (mem w reply) 10000000 rd.input.rc = bytes rd.input.words 10000000 rd.input.rc := by
  have hit : (Read.probe rd).image = .buffer (bytes rd.input.words 10000000 rd.input.rc) := by
    simp only [Read.probe,Read.image,ite_true]
    exact ite_eq_left ⟨fit,by omega⟩
  exact (h.buffer hit).1

namespace ReadTrace
variable (h : ReadTrace seed w x m rd es y a)
include h

theorem pass : mem w y 50005 = 1 ↔ Read.ok (input m) rd = true := by
  have eq : mem w y 50005 = if Read.ok (input m) rd then 1 else 0 := congrArg Report.pass h.report
  rw [eq]
  cases Read.ok (input m) rd <;> simp

theorem actual : mem w y 50006 = if Read.ok (input m) rd then rd.entry.fields.size else 0 :=
  congrArg Report.actual h.report

theorem missing : mem w y 50008 = 1 ↔ rd.entry.rc = Stat.enoent := by
  have eq : mem w y 50008 = if rd.entry.rc = Stat.enoent then 1 else 0 :=
    congrArg Report.missing h.report
  rw [eq]
  split <;> simp_all only [Nat.zero_ne_one,iff_self]

theorem closes : (es.filterMap Read.packet).filter (fun p => p.number == 3) =
    if Read.accepted (input m) rd ∧ rd.openRead.rc ≤ 2147483647 then [Read.release rd] else [] := by
  rw [h.order,Read.closes]

/-- The lookup is unconditional on this admitted pathname, even for an
absent file. Read back fields only on a successful syscall. -/
theorem lookup : ∃ u reply, ReadAt seed w x es y a 0 (Read.lookup m rd) u reply ∧
    (rd.entry.rc = 0 → Read.fields (mem w reply) = rd.entry.fields) := by
  obtain ⟨u,r,live⟩ := h.physical (i := 0) (p := Read.lookup m rd) rfl
  exact ⟨u,r,live,fun ok => (live.stat (by simp only [Read.lookup,ite_eq_left ok])).2⟩

theorem opening (accept : Read.accepted (input m) rd = true) :
    ∃ u reply, ReadAt seed w x es y a 1 (Read.opening m rd) u reply := by
  apply h.physical
  rw [Read.schedule,ite_eq_left accept]
  rfl

/-- Follow and no-follow are paired at the two actual instruction inputs,
including when the open returns an error. -/
theorem flags (accept : Read.accepted (input m) rd = true) :
    ∃ u r v t, ReadAt seed w x es y a 0 (Read.lookup m rd) u r ∧
      ReadAt seed w x es y a 1 (Read.opening m rd) v t ∧
      ((m 50000 = 1 ∧ (Raw.args u).arg4 = 0 ∧ (Raw.args v).arg3 = 526592) ∨
       (m 50000 = 2 ∧ (Raw.args u).arg4 = 256 ∧ (Raw.args v).arg3 = 657664)) := by
  obtain ⟨u,r,first,_⟩ := h.lookup
  obtain ⟨v,t,second⟩ := h.opening accept
  have stat := first.args
  have op := second.args
  simp only [Read.used,first.number,Read.lookup,List.cons.injEq,and_true] at stat
  simp only [Read.used,second.number,Read.opening,List.cons.injEq,and_true] at op
  refine ⟨u,r,v,t,first,second,?_⟩
  rw [stat.2.2.2,op.2.2]
  rcases h.mode with one | two
  · exact .inl ⟨one,by rw [one]; decide⟩
  · exact .inr ⟨two,by rw [two]; decide⟩

theorem descriptor (accept : Read.accepted (input m) rd = true) (fd : rd.openRead.rc ≤ 2147483647) :
    ∃ u reply, ReadAt seed w x es y a 2 (Read.descriptor rd) u reply ∧
      (rd.descriptor.rc = 0 → Read.fields (mem w reply) = rd.descriptor.fields) := by
  obtain ⟨u,r,live⟩ := h.physical (i := 2) (p := Read.descriptor rd)
    (by rw [Read.schedule_opened accept fd]; rfl)
  exact ⟨u,r,live,fun ok => (live.stat (by simp only [Read.descriptor,ite_eq_left ok])).2⟩

/-- At every reached read, even a failed one, the two translated stat
images are regular and agree on identity and size. No assertion is made
about whether that identity still names a file outside the machine. -/
theorem metadata (reach : Read.reached (input m) rd = true) :
    ∃ u r v t, ReadAt seed w x es y a 0 (Read.lookup m rd) u r ∧
      ReadAt seed w x es y a 2 (Read.descriptor rd) v t ∧
      LinuxMetadata.regular (r.reg .rax).toNat (Read.fields (mem w r)) = true ∧
      LinuxMetadata.regular (t.reg .rax).toNat (Read.fields (mem w t)) = true ∧
      (Read.fields (mem w t)).id = (Read.fields (mem w r)).id ∧
      (Read.fields (mem w t)).size = (Read.fields (mem w r)).size ∧
      (Read.fields (mem w r)).size = rd.entry.fields.size ∧ rd.entry.fields.size ≤ m 50003 := by
  obtain ⟨accept,fd,check⟩ := Read.reached_iff.mp reach
  obtain ⟨reg,limit,_⟩ := Read.accepted_iff.mp accept
  simp only [Read.checked,Read.identified,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨u,r,first,entry⟩ := h.lookup
  obtain ⟨v,t,second,desc⟩ := h.descriptor accept fd
  refine ⟨u,r,v,t,first,second,?_⟩
  rw [entry ((LinuxMetadata.regular_iff ..).mp reg).1,
    desc ((LinuxMetadata.regular_iff ..).mp check.1.1).1,first.rc,second.rc]
  exact ⟨reg,check.1.1,check.1.2,check.2,rfl,limit⟩

theorem probe (reach : Read.reached (input m) rd = true) :
    ∃ u reply, ReadAt seed w x es y a 3 (Read.probe rd) u reply := by
  apply h.physical
  rw [Read.schedule_reached reach]
  rfl

/-- The index shifts left if descriptor validation failed. A short read,
a read error or a nonzero close reply cannot remove the attempt. -/
theorem release (accept : Read.accepted (input m) rd = true) (fd : rd.openRead.rc ≤ 2147483647) :
    ∃ u reply, ReadAt seed w x es y a (if Read.checked rd then 4 else 3) (Read.release rd) u reply := by
  apply h.physical
  rw [Read.schedule_opened accept fd]
  split <;> rfl

/-- The successful service result comes from the syscall at index 3,
including for an empty file. The final equality resolves every payload
byte through the kernel write mapping and reads a full caller word at RET. -/
theorem transfer (width : m 50004 = 1) (yes : mem w y 50005 = 1) :
    ∃ u reply, ReadAt seed w x es y a 3 (Read.probe rd) u reply ∧
      mem w y 50006 = rd.entry.fields.size ∧ (reply.reg .rax).toNat = mem w y 50006 ∧
      bytes (mem w reply) 10000000 (mem w y 50006) = bytes rd.input.words 10000000 rd.entry.fields.size ∧
      data w y m = codes (bytes (mem w reply) 10000000 (mem w y 50006)) ∧
      ∀ j < mem w y 50006, ∃ z,
        Hardware.MemoryAccess.check w.env .write (addr 10000000+j) = .ok z ∧
        mem w y (m 50002+j) = (reply.mem z).toNat := by
  have ok := h.pass.mp yes
  have size := h.actual.trans (ite_eq_left ok)
  obtain ⟨reach,got,_⟩ : Read.reached (input m) rd = true ∧
      rd.input.rc = rd.entry.fields.size ∧ rd.close.rc = 0 := by
    simpa only [Read.ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  obtain ⟨cap,_,_,_,count⟩ := Read.bounds (Read.reached_iff.mp reach).1
  change rd.entry.fields.size = m 50004 * Read.count (input m) rd at count
  rw [width,Nat.one_mul] at count
  obtain ⟨u,reply,live⟩ := h.probe reach
  have readback := live.readback cap (by omega)
  rw [got] at readback
  have eq : bytes (mem w reply) 10000000 (mem w y 50006) =
      bytes rd.input.words 10000000 rd.entry.fields.size := by rw [size,readback]
  have data_eq := h.unpack yes
  have unpack := HostPath.unpack_codes (bytes (mem w reply) 10000000 (mem w y 50006))
  rw [bytes_length] at unpack
  rw [width,← eq,← count,← size,unpack] at data_eq
  refine ⟨u,reply,live,size,live.rc.trans (got.trans size.symm),eq,data_eq,?_⟩
  intro j hj
  rw [data,width,Nat.div_one] at data_eq
  have word := congrArg (fun xs : List Nat => xs[j]?) data_eq
  have okj : j < (bytes (mem w reply) 10000000 (mem w y 50006)).length := by rwa [bytes_length]
  obtain ⟨z,_,store,byte⟩ := mapped_byte (by unfold LinuxSeed.hostWords; omega)
    (rfl : bytes (mem w reply) 10000000 (mem w y 50006) = _) okj
  refine ⟨z,store,?_⟩
  rw [byte]
  simpa only [cells,codes,List.getElem?_map,List.getElem?_range hj,List.getElem?_eq_getElem okj,
    Option.map_some,Option.some.injEq] using word

end ReadTrace
end FormLang.Stage2.ProofGate.FileSlot
