"""Reconstruct the pre-adaptive scratch convention for historical experiments."""


def normalized(source):
    chunks = source.split(".globl ")
    read = "vmovdqu ymm13, [rcx+32]"
    shifts = "\nvpsrlq ymm14, ymm14, 63\nvpsrlq ymm13, ymm13, 63"
    raw = "vmovdqu [rcx], ymm6\nvmovdqu [rcx+32], ymm5"
    if read + shifts not in source:
        return source
    for i, chunk in enumerate(chunks):
        a, b = (2, 4) if chunk.startswith("quad_") else (7, 8)
        stores = (
            f"vpsrlq ymm{a}, ymm6, 63\nvpsrlq ymm{b}, ymm5, 63\n"
            f"vmovdqu [rcx], ymm{a}\nvmovdqu [rcx+32], ymm{b}"
        )
        chunks[i] = chunk.replace(read + shifts, read).replace(raw, stores)
    return ".globl ".join(chunks)
