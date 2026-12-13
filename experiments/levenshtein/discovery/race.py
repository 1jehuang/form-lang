"""Render matched symmetric versus asymmetric timings without mixing cores."""
import json
from pathlib import Path
from statistics import median
import subprocess
import sys

from PIL import Image, ImageDraw
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lev_history import LOG
from matrix.bounce import label


def pair(rows, size):
    if [r.get('variant') for r in rows] != ['joint','asymmetric','asymmetric','joint']*4:
        raise ValueError('incomplete comparison')
    if len({(r['affinity'],r['cpu'],r['input_sha256']) for r in rows})!=1:
        raise ValueError('mixed inputs or hardware')
    if not all(r['protocol']=='encoding-worker' and r['n']==51 for r in rows):
        raise ValueError('wrong timing protocol')
    a,b = [median(r['median_ms'] for r in rows if r['variant']==v) for v in ['joint','asymmetric']]
    return size,a,b


def main(output):
    with LOG.open() as f:
        rows = [r for r in map(json.loads,f) if r['protocol']=='encoding-worker' and r['affinity']=='1']
    runs = []
    for size,digest in [(72,'9e13d68c'),(88,'5f2b0ced')]:
        group = [r for r in rows if r['input_sha256'].startswith(digest)]
        runs.append(pair([r for r in group if r['run']==group[-1]['run']],size))
    base = Image.new('RGB',(1080,1350),'#0d1627')
    d = ImageDraw.Draw(base)
    label(d,(540,90),'FORM  /  LEVENSHTEIN',54,'#ffffff')
    label(d,(540,160),'GPU-synthesized state encoding',38,'#b7caff')
    bars = []
    for j,(size,a,b) in enumerate(runs):
        y = 290 + 475*j
        label(d,(70,y),f'{size} words',43,'white',anchor='lm')
        label(d,(1010,y),f'{100*(1-b/a):.1f}% less time',36,'#7aebc2',anchor='rm')
        for i,(name,ms,color) in enumerate([('Symmetric',a,'#78afff'),('Asymmetric',b,'#7aebc2')]):
            cy = y+95+155*i
            label(d,(70,cy),name,35,color,anchor='lm')
            label(d,(1010,cy),f'{ms:.4f} ms',35,color,anchor='rm')
            d.rounded_rectangle((70,cy+40,1010,cy+100),30,fill='#263956')
            bars.append((ms,cy+70,color))
    label(d,(540,1205),'Core Ultra X9 388H  /  CPU 1  /  1,000× slow motion',26,'white')
    label(d,(540,1264),'8 medians of 51 calls  ·  Every pair checked',26,'#b7caff')
    cmd = ['ffmpeg','-v','error','-n','-f','rawvideo','-pix_fmt','rgb24','-s','1080x1350',
           '-r','60','-i','-','-an','-c:v','libx264','-threads','4','-preset','veryfast',
           '-pix_fmt','yuv420p','-movflags','+faststart',output]
    with subprocess.Popen(cmd,stdin=subprocess.PIPE) as proc:
        for frame in range(600):
            im=base.copy()
            draw=ImageDraw.Draw(im)
            for ms,y,color in bars:
                x=100+int(880*min(1,max(0,((frame%150)/60-.3)/ms)))
                draw.rounded_rectangle((70,y-30,x+30,y+30),30,fill=color)
                draw.ellipse((x-21,y-21,x+21,y+21),fill='white')
            proc.stdin.write(im.tobytes())
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('encode failed')


if __name__=='__main__':
    main(sys.argv[1])
