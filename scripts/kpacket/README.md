# KPacket

Run `python3 scripts/kpacket/check.py` from the checkout with the pinned Lean
installed, local ByteMem and Backend.X64 oleans, Python 3.9+, Linux x86-64
(4 KiB pages) and cc. The runner checks KPacket in a temporary overlay,
emits real x64 objects, and compares the return and every arena byte against
an independent model. Child processes exercise inaccessible pages, including
an intentional SIGSEGV for a discarded-load mutant (core dumps disabled).
Other mutants bypass each credit, ignore truncation, redirect a write or stop
after one byte. No Lake fetch, network, physical I/O or deployment.

Trusted ingress binds a directed channel to distinct 4 KiB tenant pages at
GP + 4096 * tenant, with independently provisioned byte windows. Authenticate
both grants outside this entrypoint. Supply `(declared, actual, readCredit,
writeCredit)` as unsigned SysV arguments. Actual is the trusted available
frame length, not a second sender assertion. Credits are live prefix lengths
clamped to the installed windows, not counters debited by the routine. Zero
revokes. Only exact frames of 1..1500 bytes fitting both prefixes succeed.
The result is bytes delivered, zero on rejection. Scratch is kernel private.

`contract` links completed ISA runs to the exact guarded Sys execution and
packed byte result. `confinement` restricts every executed data access by
direction, grant and tenant. `read_isolation` relates two runs and `frame`
protects even neighboring bytes of a modified word. Assume well-formed packed
memory, nonaliasing mapped windows without address wrap and serialized access
through return. No partial delivery means validation precedes all payload I/O
and success copies the full frame. Not fault recovery, concurrent publication,
side-channel protection or proof of the native object/linker.
