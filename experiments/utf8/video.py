"""Render paired UTF-8 races with the Levenshtein ball renderer."""
from pathlib import Path
from statistics import median
import subprocess
import sys
from PIL import Image, ImageDraw

HERE = Path(__file__).resolve().parent
MATRIX = HERE.parent / 'levenshtein' / 'matrix'
sys.path.insert(0, str(MATRIX))
from bounce import BG, FIELD, FPS, H, W, draw_ball, label

SLOW = 18000


def results(file):
    rows = {}
    for line in (HERE / file).read_text().splitlines():
        if line.endswith('x'):
            name, a, b, c, _ = line.split()
            rows.setdefault(name, []).append((float(a), float(b), float(c)))
    if len(rows) != 7 or any(len(v) != 5 for v in rows.values()):
        raise ValueError('expected seven fixtures and five runs')
    return {k: tuple(map(median, zip(*v))) for k,v in rows.items()}


def backdrop():
    base = Image.new('RGB', (W,H), BG)
    d = ImageDraw.Draw(base)
    label(d, (540, 68), 'UTF-8 Validation', 54, '#1a191d')
    label(d, (540, 121), 'FORM · BASE vs SUPER OPTIMIZATION vs simdutf', 25, '#0971b4')
    logo = Image.open(MATRIX / 'form-solids.png')
    logo.thumbnail((40,40), Image.Resampling.LANCZOS)
    lanes = []
    for i, (key,(form,simd,standard)) in enumerate(results('results.txt').items()):
        y = 151 + 160*i
        d.rectangle((34,y,1046,y+157), fill=FIELD)
        title = {'Invalid-last':'Invalid final byte','Latin':'Accented Latin','Sparse':'Mostly ASCII'}.get(key,key)
        label(d, (55,y+18), title, 22, '#303139', True, 'lm')
        label(d, (1024,y+18), f'Form Super / simdutf  {form/simd:.2f}×', 21, '#0971b4', True, 'rm')
        for j,(name,gb,color,bg) in enumerate([
            ('Form Super',form,'#ff1a85','#112954'),
            ('simdutf',simd,'#21b9ea','#414043'),
            ('Form Base',standard,'#e28924','#164141')]):
            cy = y+52+41*j
            if j == 1:
                d.rounded_rectangle((52,cy-17,86,cy+17),6,fill='#17171f')
                label(d,(69,cy),'U8',18,'white')
            else:
                base.paste(logo,(69-logo.width//2,cy-logo.height//2),logo)
            d.rectangle((106,cy-19,433,cy+18),fill=bg)
            d.rectangle((106,cy-19,110,cy+18),fill=color)
            label(d,(119,cy),f'{name} ({gb:.2f} GB/s)',21,'white',j!=1,'lm')
            lanes.append((cy, (1<<20)/(gb*1e6), color))
    label(d,(540,1309),'1 MiB per round trip · 1/18,000 speed · 5-run medians',23,'#5f5e64',False)
    return base,lanes


def render(dest):
    base,lanes = backdrop()
    cmd = ['ffmpeg','-v','error','-n','-f','rawvideo','-pix_fmt','rgb24','-s',f'{W}x{H}',
           '-r',str(FPS),'-i','-','-an','-c:v','libx264','-preset','veryfast','-threads','6',
           '-crf','16','-pix_fmt','yuv420p','-movflags','+faststart',dest]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as proc:
        for n in range(16*FPS):
            frame = base.copy()
            for y,ms,color in lanes:
                draw_ball(frame,y,n/FPS,ms,SLOW,color)
            proc.stdin.write(frame.tobytes())
    if proc.returncode:
        raise RuntimeError('encode failed')


if __name__ == '__main__':
    render(sys.argv[1])
