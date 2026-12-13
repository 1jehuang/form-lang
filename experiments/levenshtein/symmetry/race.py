"""Render a paired comparison from the four alternating symmetry trials."""
import argparse
from pathlib import Path
from statistics import median
import subprocess
import sys
from PIL import Image, ImageDraw

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'matrix'))
from bounce import label


def render(log, destination):
    runs = []
    for line in log.read_text().splitlines():
        if line.endswith(': 3828 pairs'):
            runs.append({})
        elif line.endswith(' pairs'):
            runs.append(None)
        elif runs and runs[-1] is not None and ' median ms ' in line:
            name, ms = line.split(' median ms ')
            runs[-1][name] = float(ms)
    runs = [r for r in runs if r is not None]
    if len(runs) != 2 or not all(r['automatic'] < r['baseline'] for r in runs):
        raise ValueError('expected two improving 88-word comparisons')
    old, new = [median(r[k] for r in runs) for k in ['baseline','automatic']]
    base = Image.new('RGB', (1080, 1080), '#0d1627')
    d = ImageDraw.Draw(base)
    label(d, (540,110), 'FORM  /  LEVENSHTEIN', 55, '#ffffff')
    label(d, (540,195), '88 words   ·   3,828 pairs   ·   CPU 2', 32, '#93accf')
    label(d, (540,278), '25-word suffix  /  four-lane sweeps per block', 30, '#ffffff')
    for i, (name, ms, count, color) in enumerate([
            ('Triangular',old,84,'#77b3ff'), ('Cyclic',new,75,'#72e7b2')]):
        y = 385 + 205*i
        label(d,(68,y),name,39,color,anchor='lm')
        label(d,(1010,y),f'{count} sweeps   {ms:.4f} ms',34,'#ffffff',anchor='rm')
        d.rounded_rectangle((70,y+48,1010,y+108),22,fill='#253955')
    label(d,(540,820),f'{100*(1-new/old):.1f}% less time',62,'#72e7b2')
    label(d,(540,925),'Mean of two 80-call medians · full workload',29,'#ffffff')
    label(d,(540,984),'1,000× slow motion · every pair checked',27,'#93accf')
    cmd = ['ffmpeg','-v','error','-n','-f','rawvideo','-pix_fmt','rgb24','-s','1080x1080',
           '-r','60','-i','-','-an','-c:v','libx264','-threads','4','-preset','veryfast',
           '-pix_fmt','yuv420p','-movflags','+faststart',str(destination)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as proc:
        for frame in range(600):
            im=base.copy()
            draw=ImageDraw.Draw(im)
            for i,(ms,color) in enumerate([(old,'#77b3ff'),(new,'#72e7b2')]):
                fraction=min(1,max(0,(frame/60 % 3.33 - .35)/ms))
                y=433+205*i
                x=100+int(880*fraction)
                draw.rounded_rectangle((70,y,x+30,y+60),22,fill=color)
                draw.ellipse((x-21,y+9,x+21,y+51),fill='white')
            proc.stdin.write(im.tobytes())
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('encoding failed')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    render(args.log,args.output)
