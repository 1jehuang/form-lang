import sys
sys.argv=['x','0','/dev/null','0']
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'gen-bus-sched.py')).read().split("shift=int")[0]
exec(src)
def bN(b): return (b,b.bit_length())
def shl8(x): return (x[0]<<8,x[1]+8)
def sword(a,b,c,d): return nadd(a,shl8(nadd(b,shl8(nadd(c,shl8(d))))))
def lowK(k,x): return (x[0]&((1<<k)-1),k)
NAT={1:'one',2:'two',3:'three',5:'five',12:'(add six six)'}
def decode(pc):
    B=[bN(byte(pc+j)) for j in range(12)]; b=byte(pc)
    if b in (0xb9,0xbb,0xbf):
        r={0xb9:'(n1 nz)',0xbb:'(n1 (n1 nz))',0xbf:'(n1 (n1 (n1 nz)))'}[b]
        return f'omov {r} {LN(sword(*B[1:5]))}',5
    if b==0xe9: return f'ojmp {LN(sword(*B[1:5]))}',5
    if b==0xfa: return 'ocli',1
    if b==0xfc: return 'ocld',1
    if b==0x31: return f'ozero {LN(nadd((0,0),lowK(3,B[1])))}',2
    if b==0x48: return f'ostore {LN(sword(*B[4:8]))}',12
    if b==0xf3: return 'ostos',3
    raise Exception(hex(b))
