"""Reconstruct the symmetric control for historical mask and schedule trials."""
from .compare import variants


def pre_parity(text):
    if 'vpxor ymm5, ymm5, ymm4' in text:
        from cascade.race import rewrite
        return rewrite(text, False, False)
    return text


def symmetric(text):
    text = pre_parity(text)
    text, marker, windows = text.partition('# overlapping windows')
    loops = text.split('.p2align')
    for i in range(1,len(loops)):
        body = loops[i]
        if '_next' not in body:
            body = body.replace('vpandn ymm1, ymm6, ymm3', 'vpor ymm6, ymm6, ymm14\nvpandn ymm1, ymm6, ymm3')
            for m in ('ymm10','ymm12','ymm8'):
                instr = f'vpandn {m}, ymm6, ymm3'
                body = body.replace(instr,'vpor ymm6, ymm6, ymm14\n'+instr)
        for n in (0,9,11,7):
            p,m = f'ymm{n}',f'ymm{n+1}'
            for width in 'qdw':
                original = list(variants(p,m,width))[1]
                changed = f'''vpand ymm5, ymm2, {p}
vpor ymm6, {p}, ymm2
vpadd{width} ymm4, ymm5, {p}
vpor ymm6, ymm6, ymm4
vpandn ymm4, ymm4, {p}
vpandn ymm6, {m}, ymm6
vpor ymm5, ymm5, ymm4'''
                body = body.replace(changed,original)
            old = f'''vpand {m}, ymm3, ymm6
vpxor {p}, ymm3, ymm15
vpandn {p}, ymm6, {p}
vpor {p}, {p}, ymm5'''
            new = f'''vpandn {m}, ymm6, ymm3
vpandn {p}, ymm5, ymm3
vpandn {p}, {p}, ymm6'''
            body = body.replace(new,old)
        loops[i] = body
    result = '.p2align'.join(loops)
    if result.count('vpandn ymm6, ymm4, ymm6') != 60 or result.count('vpor ymm6, ymm6, ymm14') != 60:
        raise ValueError('unexpected emitter layout')
    return result + marker + windows
