# Related-job supervisor exercise

`scripts/kprocess/check.sh` builds emitted x86-64 Form routines into the
existing freestanding x86 monitor. For explicit hardware virtualization run
`scripts/kprocess/check.sh kvm`. No disk, socket endpoint or external peer is
attached. The service ELF and its admission policy are unchanged.

The fixture has one trusted parent and a preallocated, initially disabled
child. At the first yield, the supervisor rejects an oversized clone, copies
the parent's 512-word **data page** into the child's disjoint page and an
eight-word supervisor context through `KProcess.finish`, then publishes the
child's runnable token. A failed finish consumes the staged generation but
cannot run. The child has its own entry, stack and page tables. It changes its copy. The supervisor rejects a forged storage
owner, short credit and truncated frame before allowing one eight-byte
return packet. The parent checks the received value, original word and guard.
Both tasks check distinct volatile records. The parent attempts a nonblocking
wait while the child is live and yields. The child exits with status 42.
The parent reaps that value exactly once, reuses the slot and checks stale
PID rejection. Each process event goes through the bounded Form TX routine;
a timeout fails the boot. The completion banner remains in assembly. The
external oracle requires `F P W B A` on separate lines, normal completion
and QEMU's expected exit status. Failure to schedule either task is a failure.

This is **not** POSIX fork, a persistent filesystem, a NIC or a general
syscall dispatcher. Only these related tasks authorize the copy and packet.
Do not copy one customer's data into another customer's job. The tests use
fixed inputs, protected memory, serialized traps and one fresh boot per run.
The general Sys proofs concern the individual primitives; assembly integration
is tested, not proved. The linker asserts all physical aliases needed by the
compiled grants. The separate `KBootQuota` check concerns the normal paired
service, not this related-job fixture.

The same fixture now runs `KOwnedMap` operations from the generated supervisor
objects. This ledger is separate from the static hardware page tables. Parent
and child share a tenant partition, not mappings. Reject duplicate issuance,
a PID mismatch and a frame in the other partition. Revoke before child exit,
then verify stale mapping tickets cannot unmap a newly issued frame and the
parent mapping survives. The map and process epochs are distinct. This does
not implement hardware page-table changes, shootdown or DMA revocation.
