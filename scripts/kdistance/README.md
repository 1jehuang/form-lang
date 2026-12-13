# Bounded Hamming guest

From the repository root:

```sh
lake build FormLang.Backend.X64DistanceResume
lake env lean scripts/kdistance/Check.lean
```

`KDistance.check` takes decoded byte lists. Both lengths must match and
be at most 31. Start at zero, with gas equal to code length. Each digit
below denotes one **whole opcode byte** (`00` or `01`), not a packed bit.
Spaces separate successive input bytes.

| Left hex | Right hex | Opcodes in submission order | Fuel | Result |
| --- | --- | --- | ---: | ---: |
| empty | empty | empty | 0 | 0 |
| ff | ff | 00000000 | 8 | 0 |
| 0100 | 0080 | 10000000 00000001 | 16 | 2 |
| ab55 | a0ff | 11010000 01010101 | 16 | 7 |
| 55 repeated 31 times | aa repeated 31 times | 11111111 repeated 31 times | 248 | 248 |

Reject empty versus `00` in either order and two 32-byte zero strings.
`Check.lean` checks the exact programs and runs the Lean interpreter.
`charged` concerns successful abstract dispatch. `returned` and `isolated`
assume accepted images, valid low-body entries and returning paths as in
`X64Bitset`. They cover neither host translation nor timing or live VM state.

`Guest.DistanceResume.result` proves that after arbitrary compliant pauses,
registers 8 and 9 contain 1 and the exact natural distance. `isolated`
compares these registers across distinct tenant IDs, images, accounts and
pause histories for the same job. `remaining` gives a completion witness
within the body budget after any finite prefix. The pause contract requires
restored live registers, flags, input words and the permitted translation.
The proof does not establish that the physical interrupt handler meets that
contract or that a scheduler will actually resume a job.
