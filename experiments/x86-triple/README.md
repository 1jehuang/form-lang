# Wrapping triple on x86-64

From the repository root, run:

```sh
lake env lean FormLang/Experiments/X86TripleFusion.lean
obj=$(mktemp)
as --64 experiments/x86-triple/triple.s -o "$obj"
objdump -d -Mintel "$obj"
```

| Function | Observed instruction bytes (including RET) | Instructions | Bytes |
| --- | --- | ---: | ---: |
| `triple_separate` | `48 8d 04 3f` / `48 01 f8` / `c3` | 3 | 8 |
| `triple_fused` | `48 8d 04 7f` / `c3` | 2 | 5 |

The proof compares the modeled RAX results for every 64-bit RDI input under
System V AMD64, including overflow. It does not verify a binary decoder.
The fused sequence preserves arithmetic flags that the separate ADD writes.
Use this substitution only where those flags are dead. The counts compare
these two encodings only, not latency or global optimality.
