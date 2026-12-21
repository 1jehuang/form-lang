import sys,struct
from pathlib import Path
sys.path.insert(0,'/home/jeremy/.jcode/scratch')
d=Path('/home/jeremy/form-lang/.lake/serverless/resident.elf').read_bytes()
phoff=struct.unpack_from('<I',d,28)[0]; nseg=struct.unpack_from('<H',d,44)[0]
segs=[]
for i in range(nseg):
    t,off,va,pa,fs,ms,fl,al=struct.unpack_from('<8I',d,phoff+32*i)
    if t==1: segs.append((pa,off,fs,ms))
def byte(a):
    for pa,off,fs,ms in segs:
        if pa<=a<pa+ms: return d[off+a-pa] if a-pa<fs else 0
    return 0xa5
def word(a): return sum(byte(a+i)<<(8*i) for i in range(8))
def L(x): return 'nz' if x==0 else f'(n{x&1} {L(x>>1)})'
def nadd(a,b):
    w=a[1]+b[1]; v=a[0]+b[0]
    return (v,w+1) if v>=(1<<w) else (v,w)
def ofU(k):
    r=(0,0)
    for _ in range(k): r=nadd(r,(1,1))
    return r
def LN(n):
    v,l=n; t='nz'
    for i in reversed(range(l)): t=f'(n{(v>>i)&1} {t})'
    return t
NAT={3:'three',2:'two',1:'one',0:'zero'}
LENS=[5,5,1,1,2,12,12,12,5,5]
def mkpcs():
    p=(0x100629,21); out=[]
    for i,ln in enumerate(LENS):
        p=nadd(p,ofU(ln))
        if i==1: p=nadd(p,(0x1d9cd,41))
        out.append(p)
    return out
PCS=mkpcs()
kinds=['mov','jmp','cli','cld','zero','store','store','store','mov','mov']+['stos']*12

def bN(b): return (b,b.bit_length())
def shl8(x): return (x[0]<<8,x[1]+8)
FORMS={}
def walk(o,p,root,va,M,P,ME_,VR_):
    """returns (Mreal_next_term, Ptwin_name, me_proof_name, vr_name)"""
    b=L(root); t=root; w,u,xx='yes','yes','no'; vaL=L(va)
    W=[]; Mc=M; Pc=P; Vc=VR_; acc=[]  # acc: (aL, aS, Mprev, Pprev, Vprev)
    kind=None
    for lvl in (3,2,1,0):
        sh=12+9*lvl; aSv=t+8*((va>>sh)&511); x=word(aSv)
        aL=f'(bslot {b} {vaL} {NAT[lvl]})'; aS=f'{p}a{lvl}'
        W.append((lvl,b,w,u,xx,Mc))
        o.append(f'def {aS} : N := {L(aSv)}')
        ev=FORMS.get(aSv+7,bN(byte(aSv+7)))
        for j in range(6,-1,-1): ev=nadd(FORMS.get(aSv+j,bN(byte(aSv+j))),shl8(ev))
        x=ev[0]
        o.append(f'def {p}e{lvl} : N := {LN(ev)}')
        W8=['zero','one','two','three','four','five','six','seven']
        for j in range(8):
            o.append(f'def {p}c{lvl}{j} : N := {L(aSv+j)}')
            o.append(f'theorem {p}k{lvl}{j} : Eq Nat (val (nadd {aS} (ofU {W8[j]}))) (val {p}c{lvl}{j}) := neq_sound (nadd {aS} (ofU {W8[j]})) {p}c{lvl}{j} (eq_refl yes)')
        cs=' '.join(f'{p}c{lvl}{j}' for j in range(8)); ks=' '.join(f'{p}k{lvl}{j}' for j in range(8)); ms=' '.join(f'({Pc} {p}c{lvl}{j})' for j in range(8))
        o.append(f'theorem {p}r{lvl} : Eq N (bword {Pc} {aS}) {p}e{lvl} := @eq_trans N (bword {Pc} {aS}) (bvF8 {ms}) {p}e{lvl} (bw_pin {Pc} {Vc} {aS} {cs} {ks}) (eq_refl {p}e{lvl})')
        o.append(f'theorem {p}s{lvl} : Eq Nat (val {aL}) (val {aS}) := neq_sound {aL} {aS} (eq_refl yes)')
        mePc = ME_ if lvl==3 else f'{p}me{lvl+1}'
        o.append(f'theorem {p}h{lvl} : Eq N (bword {Mc} {aL}) {p}e{lvl} := @eq_trans N (bword {Mc} {aL}) (bword {Pc} {aL}) {p}e{lvl} (me_word {Mc} {Pc} {mePc} {aL}) (@eq_trans N (bword {Pc} {aL}) (bword {Pc} {aS}) {p}e{lvl} (bv_word {Pc} {Vc} {aL} {aS} {p}s{lvl}) {p}r{lvl})')
        pres=x&1; ps=(x>>7)&1
        if not pres:
            o.append(f'theorem {p}p{lvl} : Eq Bit (present {p}e{lvl}) no := eq_refl no'); kind='miss'; break
        o.append(f'theorem {p}p{lvl} : Eq Bit (present {p}e{lvl}) yes := eq_refl yes')
        Mn=f'(baccess {Mc} {aL})'; Pn=f'{p}P{lvl}'
        b0=FORMS.get(aSv,bN(byte(aSv)))
        vA=b0 if (b0[0]>>5)&1 else nadd(b0,(32,6))
        FORMS[aSv]=vA
        xv=f'{p}x{lvl}'
        o.append(f'def {xv} : N := {LN(vA)}')
        o.append(f'theorem {p}y{lvl} : Eq N (setA ({Pc} {aS})) {xv} := eq_refl {xv}')
        o.append(f'def {Pn} : X86Mem := xupd {Pc} {aS} {xv}')
        o.append(f'theorem {p}v{lvl} : VR {Pn} := vr_upd {Pc} {Vc} {aS} {xv}')
        o.append(f'theorem {p}me{lvl} : ME {Mn} {Pn} := me_trans {Mn} (baccess {Pc} {aS}) {Pn} (me_acc {Mc} {Pc} {mePc} {Vc} {aL} {aS} {p}s{lvl}) (me_eq (baccess {Pc} {aS}) {Pn} (@eq_congr N X86Mem (setA ({Pc} {aS})) {xv} (fun (z : N) => xupd {Pc} {aS} z) {p}y{lvl}))')
        if lvl==0: kind='leaf'; Mc,Pc,Vc=Mn,Pn,f'{p}v{lvl}'; break
        assert not ps
        o.append(f'theorem {p}b{lvl} : Eq Bit (andB (bigLvl {NAT[lvl-1]}) (psBit {p}e{lvl})) no := eq_refl no')
        Mc,Pc,Vc=Mn,Pn,f'{p}v{lvl}'
        b=f'(nextBase {p}e{lvl})'; t=x&0xffffffffff000
        w,u,xx=f'(andB {w} (wBit {p}e{lvl}))',f'(andB {u} (uBit {p}e{lvl}))',f'(orB {xx} (xdBit {p}e{lvl}))'
    def wt(i): lv,b_,w_,u_,x_,m=W[i]; return f'(wrMem (walkBytes {vaL} {NAT[lv]} {b_} {w_} {u_} {x_} {m}))'
    last=len(W)-1; lv,b_,w_,u_,x_,m=W[last]
    if kind=='leaf': pf=f'(wk_leaf {vaL} {b_} {w_} {u_} {x_} {m} {p}e{lv} {p}h{lv} {p}p{lv})'
    else: pf=f'(wk_miss {vaL} {b_} {NAT[lv-1]} {w_} {u_} {x_} {m} {p}e{lv} {p}h{lv} {p}p{lv})'
    for i in range(last-1,-1,-1):
        lv,b_,w_,u_,x_,m=W[i]
        dd=f'(wk_down {vaL} {b_} {NAT[lv-1]} {w_} {u_} {x_} {m} {p}e{lv} {p}h{lv} {p}p{lv} {p}b{lv})'
        pf=f'(@eq_trans X86Mem {wt(i)} {wt(i+1)} {Mc} {dd} {pf})'
    o.append(f'theorem {p}_walk : Eq X86Mem {wt(0)} {Mc} := {pf}')
    if kind=='miss':
        mefin = ME_ if last==0 else f'{p}me{W[last][0]+1}'
    else: mefin=f'{p}me0'
    o.append(f'theorem {p}_me : ME {wt(0)} {Pc} := me_trans {wt(0)} {Mc} {Pc} (me_eq {wt(0)} {Mc} {p}_walk) {mefin}')
    return Pc, f'{p}_me', Vc

exec(open('/home/jeremy/.jcode/scratch/opmodel.py').read().split('exec(src)')[1])
NAT.update({0:'zero',3:'three',1:'one',2:'two',5:'five',12:'u12n'})
shift=int(sys.argv[1]); out=sys.argv[2]; upto=int(sys.argv[3]) if len(sys.argv)>3 else 999
x=f'b{shift}'
ev=[('dma',f'(dqWrite dDevice nz nz one {L(0x5a)})'),('page',0x103000,0x201000),('dma','(dqWrite dDevice nz nz two nz)'),
    ('page',0x10d000,0x204fff),('dma','(dqRead dDevice nz (n1 nz) one)'),('dma','(dqRead dDevice nz nz one)')]
gaps=[5+shift,1,1,4,4,5]
pulses=[]
for g,e in zip(gaps,ev): pulses+=['cpu']*g+[e]
pulses+=['cpu']*(2-shift)
pulses=pulses[:upto]
def ptxt(p):
    if p=='cpu': return 'pcpu'
    if p[0]=='dma': return f'(pio (beDma {p[1]}))'
    return f'(pio (bePage {L(p[1])} {L(p[2])}))'
o=['import BusMeD','',f'# checkBus schedule shift {shift}, generated by gen-bus-sched.py.']
n=len(pulses)
for i in range(n,-1,-1):
    o.append(f'def {x}T{i} : PLs := ' + ('pqnil' if i==n else f'pqcons {ptxt(pulses[i])} {x}T{i+1}'))
st=dict(P=L(0x100629),R='cbR0',Z='no',D='yes',I='yes',ST='bsnil')
S='cbS0'; M='busImage'; P='busImage'; MEp='(me_refl busImage)'; VRp='vr_img'; k=0
steps=[]
STOSN=[0]
DMAS=[]
RF={}
for i,p in enumerate(pulses):
    if p=='cpu':
        kind=kinds[k]; k+=1
        dd=f'{x}D{i}'; Ln=f'{x}L{i}'
        pcv=([(0x100629,21)]+PCS)[min(k-1,len(PCS))][0]
        opc,ln=decode(pcv); assert {'mov':'omov','jmp':'ojmp','cli':'ocli','cld':'ocld','zero':'ozero','store':'ostore','stos':'ostos'}[kind]==opc.split()[0]
        o.append(f'def {Ln} : Nat := {NAT[ln]}')
        op=f'{x}O{i}'
        o.append(f'def {op} : ScOp := {opc}')
        pT=f'{x}C{i}'
        o.append(f'def {pT} : N := {L(pcv)}')
        o.append(f'theorem {x}_cs{i} : Eq Nat (val (sPc {S})) (val {pT}) := neq_sound (sPc {S}) {pT} (eq_refl yes)')
        o.append(f'theorem {x}_hd{i} : Eq ScDec (bfetch {M} (sPc {S})) (odsome {op} {Ln}) := @eq_trans ScDec (bfetch {M} (sPc {S})) (bfetch {P} (sPc {S})) (odsome {op} {Ln}) (me_fetch {M} {P} {MEp} (sPc {S})) (@eq_trans ScDec (bfetch {P} (sPc {S})) (bfetch {P} {pT}) (odsome {op} {Ln}) (vr_fetch {P} {VRp} (sPc {S}) {pT} {x}_cs{i}) (eq_refl (odsome {op} {Ln})))')
        def arg(j): return opc.split(' ',1)[1] if j==1 and opc.startswith(('ojmp','ozero','ostore')) else None
        import re
        toks=[]; depth=0; cur=''
        for ch in opc.split(' ',1)[1] if ' ' in opc else '':
            cur+=ch
            if ch=='(': depth+=1
            if ch==')': depth-=1
            if depth==0 and ch==')': toks.append(cur.strip()); cur=''
        toks=[t for t in toks if t]
        rd=f'(faithfulRd {M})'
        sc=lambda s: f"scMk {s['P']} {s['R']} {s['Z']} {s['D']} {s['I']} {s['ST']} bsnil p2none"
        if kind=='stos':
            o.append(f'theorem {x}_g0{i} : Eq Bit (scOutSome (sOut {S})) no := eq_refl no')
            o.append(f'theorem {x}_g1{i} : Eq Bit (neq (sR {S} scR1) nz) no := eq_refl no')
            o.append(f'theorem {x}_g2{i} : Eq Bit (repGuard {S}) yes := eq_refl yes')
            rcx,rdi=RF[1],RF[7]
            rcxN=(rcx[0]-1,rcx[1]+1); rdiN=nadd(rdi,(8,4)); assert rcxN[0]!=0
            ns=dict(st)
            o.append(f'def {x}R{i} : ScRegs := rindexed {st["R"]} {LN(rdiN)} {LN(rcxN)}'); ns['R']=f'{x}R{i}'
            o.append(f'def {x}ST{i} : Bytes := bscons {LN(rdi)} {st["ST"]}'); ns['ST']=f'{x}ST{i}'
            RF[1],RF[7]=rcxN,rdiN
            st=ns; U=sc(st)
            o.append(f'theorem {x}_su{i} : Eq ScS (stosNext {Ln} {S}) ({U}) := eq_refl ({U})')
            ha=f'@eq_trans ScOS (sact {rd} ostos {Ln} {S}) (ossome (stosNext {Ln} {S})) (ossome ({U})) (ba_stos {rd} {Ln} {S} {x}_g0{i} {x}_g1{i} {x}_g2{i}) (@eq_congr ScS ScOS (stosNext {Ln} {S}) ({U}) ossome {x}_su{i})'
        else:
            A1=toks[0] if toks else 'nz'; A2=toks[1] if len(toks)>1 else 'nz'
            base=f"{st['P']} {st['R']} {st['Z']} {st['D']} {st['I']} {st['ST']} bsnil"
            ns=dict(st); ns['P']=f"(nadd {st['P']} (ofU {Ln}))"
            if kind=='mov':
                ha=f'ba_mov {rd} {A1} {A2} {Ln} {base}'; ns['R']=f"(rput {st['R']} {A1} {A2})"
                RF[{0xb9:1,0xbb:3,0xbf:7}[byte(pcv)]]=sword(*[bN(byte(pcv+1+j)) for j in range(4)])
            if kind=='jmp': ha=f'ba_jmp {rd} {A1} {Ln} {base}'; ns['P']=f"(nadd (nadd {st['P']} (ofU {Ln})) {A1})"
            if kind=='cli': ha=f'ba_cli {rd} {Ln} {base}'; ns['I']='no'
            if kind=='cld': ha=f'ba_cld {rd} {Ln} {base}'; ns['D']='no'
            if kind=='zero': ha=f'ba_zero {rd} {A1} {Ln} {base}'; ns['R']=f"(rput {st['R']} {A1} nz)"; ns['Z']='yes'
            if kind=='store': ha=f'ba_store {rd} {A1} {Ln} {base}'; ns['ST']=f"(bscons {A1} {st['ST']})"
            pcl=PCS[k-1]
            o.append(f'theorem {x}_pc{i} : Eq N {ns["P"]} {LN(pcl)} := eq_refl {LN(pcl)}')
            pexpr=ns['P']; ns['P']=LN(pcl)
            for c in ['R','ST']:
                if ns[c]!=st[c]:
                    ty={'R':'ScRegs','ST':'Bytes'}[c]
                    o.append(f'def {x}{c}{i} : {ty} := {ns[c]}'); ns[c]=f'{x}{c}{i}'
            st=ns
            ha=f"ba_re (sact {rd} {op} {Ln} (scMk {base} p2none)) {pexpr} {st['P']} {st['R']} {st['Z']} {st['D']} {st['I']} {st['ST']} bsnil ({ha}) {x}_pc{i}"
            U=sc(st)
        Sn=f'{x}S{i+1}'; Mn=f'{x}M{i+1}'; Pn=f'{x}P{i+1}'
        o.append(f'def {Sn} : ScS := {U}')
        o.append(f'def {Mn} : X86Mem := berase (bdelta {op} {S}) {M}')
        Pm=f'(berase (bdelta {op} {S}) {P})'
        me1=f'me_erase (bdelta {op} {S}) {M} {P} {MEp}'
        dv=None
        if kind=='store':
            pc0=([(0x100629,21)]+PCS)[k-1][0]; dv=sum(byte(pc0+4+j)<<(8*j) for j in range(4)); X=toks[0]
        if kind=='stos':
            dv=0x600000+8*STOSN[0]; STOSN[0]+=1; X=f'(sR {S} scR7)'
        if dv is None:
            o.append(f'def {Pn} : X86Mem := {P}')
            o.append(f'theorem {x}_me{i+1} : ME {Mn} {Pn} := me_trans {Mn} {Pm} {Pn} ({me1}) (me_eq {Pm} {Pn} (eq_refl {P}))')
            o.append(f'theorem {x}_vr{i+1} : VR {Pn} := {VRp}')
        else:
            aS=f'{x}E{i}'
            o.append(f'def {aS} : N := {L(dv)}')
            o.append(f'theorem {x}_ea{i} : Eq Nat (val {X}) (val {aS}) := neq_sound {X} {aS} (eq_refl yes)')
            o.append(f'def {Pn} : X86Mem := berase (bsone {aS}) {P}')
            o.append(f'theorem {x}_me{i+1} : ME {Mn} {Pn} := me_trans {Mn} {Pm} {Pn} ({me1}) (me_era1 {P} {X} {aS} {x}_ea{i})')
            o.append(f'theorem {x}_vr{i+1} : VR {Pn} := vr_erase (bsone {aS}) {P} {VRp}')
        o.append(f'theorem {x}_hf{i} : Eq BusF (bfire {S} {M}) (bfsome {Sn} {Mn}) := bg_fire {S} {M} {op} {Ln} {Sn} {x}_hd{i} ({ha})')
        steps.append(('cpu',S,M,Sn,Mn,i))
        S=Sn; M=Mn; P=Pn; MEp=f'{x}_me{i+1}'; VRp=f'{x}_vr{i+1}'
    else:
        Mn=f'{x}M{i+1}'; rs=f'{x}Q{i}'; Pn=f'{x}P{i+1}'
        if p[0]=='page':
            r,v=L(p[1]),L(p[2])
            o.append(f'def {Mn} : X86Mem := wrMem (walkBytes {v} three {r} yes yes no {M})')
            o.append(f'def {rs} : RLs := rlnil')
            o.append(f'theorem {x}_he{i} : Eq BusEv (bevent (bePage {r} {v}) {M}) (evMk {Mn} {rs}) := be_page {r} {v} {M}')
            Pw,mew,vw=walk(o,f'{x}w{i}',p[1],p[2],M,P,MEp,VRp)
            o.append(f'def {Pn} : X86Mem := {Pw}')
            o.append(f'theorem {x}_me{i+1} : ME {Mn} {Pn} := {mew}')
            o.append(f'theorem {x}_vr{i+1} : VR {Pn} := {vw}')
            evt=f'(bePage {r} {v})'
        else:
            q=p[1]
            DMAS.append((i,q,M,P,MEp))
            o.append(f'def {Mn} : X86Mem := dsMem (dstep {q} {M})')
            if q.startswith('(dqWrite'):
                parts=q[1:-1].split(' ',4)  # dqWrite dDevice nz nz n v
                nn=parts[4].split(' ',1)[0]; vv=parts[4].split(' ',1)[1] if ' ' in parts[4] else ''
                env,dv,av='dDevice','nz','nz'
                K=f'{x}K{i}'
                o.append(f'def {K} : DExL := dresolve ({env} {dv}) yes {nn} {av}')
                if nn=='one':
                    aS=f'{x}A{i}'
                    o.append(f'def {aS} : N := {L(0xfffff)}')
                    o.append(f'def {Pn} : X86Mem := xupd {P} {aS} (lowK u8 {vv})')
                    o.append(f'theorem {x}_dw{i} : Eq X86Mem (dsMem (dstep {q} {P})) (xupd {P} (dhd {K}) (lowK u8 {vv})) := dw_ok {env} {dv} {av} {nn} {vv} {P} (dcons (dhd {K}) dnil) (eq_refl (dokL (dcons (dhd {K}) dnil)))')
                    o.append(f'theorem {x}_da{i} : Eq Nat (val (dhd {K})) (val {aS}) := neq_sound (dhd {K}) {aS} (eq_refl yes)')
                    vrn=f'vr_upd {P} {VRp} {aS} (lowK u8 {vv})'
                    mep=f'me_trans {Mn} (dsMem (dstep {q} {P})) {Pn} (me_step {M} {P} {MEp} {q}) (me_trans (dsMem (dstep {q} {P})) (xupd {P} (dhd {K}) (lowK u8 {vv})) {Pn} (me_eq (dsMem (dstep {q} {P})) (xupd {P} (dhd {K}) (lowK u8 {vv})) {x}_dw{i}) (me_updv {P} (dhd {K}) {aS} (lowK u8 {vv}) {x}_da{i}))'
                else:
                    o.append(f'def {Pn} : X86Mem := {P}')
                    o.append(f'theorem {x}_dw{i} : Eq X86Mem (dsMem (dstep {q} {P})) {Pn} := dw_err {env} {dv} {av} {nn} {vv} {P} (errOf {K}) (eq_refl (derrL (errOf {K})))')
                    vrn=VRp
                    mep=f'me_trans {Mn} (dsMem (dstep {q} {P})) {Pn} (me_step {M} {P} {MEp} {q}) (me_eq (dsMem (dstep {q} {P})) {Pn} {x}_dw{i})'
                if 0: mep=f'me_trans {Mn} (dsMem (dstep {q} {P})) {Pn} (me_step {M} {P} {MEp} {q}) (me_eq (dsMem (dstep {q} {P})) {Pn} {x}_dw{i})'
            else:
                o.append(f'def {Pn} : X86Mem := {P}')
                vrn=VRp; mep=f'me_step {M} {P} {MEp} {q}'
            o.append(f'def {rs} : RLs := rlcons (dsReply (dstep {q} {M})) rlnil')
            o.append(f'theorem {x}_he{i} : Eq BusEv (bevent (beDma {q}) {M}) (evMk {Mn} {rs}) := be_dma {q} {M}')
            o.append(f'theorem {x}_me{i+1} : ME {Mn} {Pn} := {mep}')
            o.append(f'theorem {x}_vr{i+1} : VR {Pn} := {vrn}')
            o.append(f'theorem {x}_y{i} : Eq DReply (dsReply (dstep {q} {M})) (dsReply (dstep {q} {P})) := me_reply {M} {P} {MEp} {q}')
            evt=f'(beDma {q})'
        steps.append(('io',S,M,evt,Mn,i))
        M=Mn; P=Pn; MEp=f'{x}_me{i+1}'; VRp=f'{x}_vr{i+1}'
ios=[f'{x}Q{s[5]}' for s in steps if s[0]=='io']
RS='rlnil'
for r in reversed(ios): RS=f'(rlapp {r} {RS})'
o.append(f'def {x}RS : RLs := {RS}')
o.append(f'def {x}SF : ScS := {S}')
o.append(f'def {x}MF : X86Mem := {M}')
o.append(f'def {x}PF : X86Mem := {P}')
o.append(f'theorem {x}_meF : ME {x}MF {x}PF := {MEp}')
Q=f'(fun (z : BusR) => Eq BusR z (busSome {S} {M} {x}RS))'
Qs=[]; cur=Q
for s in steps:
    Qs.append(cur)
    if s[0]=='io': cur=f'(fun (z : BusR) => {cur} (brPre {x}Q{s[5]} z))'
o.append(f'theorem {x}_end : {cur} (busSome {S} {M} rlnil) := eq_refl (busSome {S} {M} {x}RS)')
pf=f'{x}_end'
for s,Qi in reversed(list(zip(steps,Qs))):
    i=s[5]
    if s[0]=='cpu':
        _,Sx,Mx,Sn,Mn,_=s; pf=f'(bg_cpu {x}T{i+1} {Sx} {Mx} {Sn} {Mn} {Qi} {x}_hf{i} {pf})'
    else:
        _,Sx,Mx,evt,Mn,_=s; pf=f'(bg_io {x}T{i+1} {Sx} {Mx} {evt} {Mn} {x}Q{i} {Qi} {x}_he{i} {pf})'
o.append(f'theorem {x}_run : Eq BusR (brun {x}T0 cbS0 busImage) (busSome {x}SF {x}MF {x}RS) := {pf}')

# ---- cut claims (Check.lean checkBus) ----
def LNv(v,l): return LN((v,l))
V5a16=LNv(0x5a,16)
perm='(deFault dfPerm (n1 nz))'
EXP={0:'dyWritten',1:f'(dyWFault {perm})',2:f'(dyRead (drErr {perm}))',3:f'(dyRead (drOk {V5a16}))'}
syms=[]
for j,(i,q,Mi,Pi,MEi) in enumerate(DMAS):
    A=f'(dsReply (dstep {q} {Mi}))'; syms.append(A)
    o.append(f'theorem {x}_y{j} : Eq DReply {A} {EXP[j]} := @eq_trans DReply {A} (dsReply (dstep {q} {Pi})) {EXP[j]} (me_reply {Mi} {Pi} {MEi} {q}) (eq_refl {EXP[j]})')
def rl(xs): 
    t='rlnil'
    for a in reversed(xs): t=f'(rlcons {a} {t})'
    return t
pf=f'(eq_refl {rl(syms)})'
cur=list(syms)
for j in range(len(syms)):
    zs=[EXP[k] if k<j else syms[k] for k in range(len(syms))]; zz=list(zs); zz[j]='z'
    pf=f'(@eq_subst DReply {syms[j]} {EXP[j]} (fun (z : DReply) => Eq RLs {x}RS {rl(zz)}) {x}_y{j} {pf})'
pass
o.append(f'theorem {x}_replies : Eq RLs {x}RS busReplies := {pf}')
# CPU cut
stores=[0x600000+8*j for j in range(11,-1,-1)]+[0x1010c4,0x101130,0x101128]
pass
o.append(f'theorem {x}_cut : Eq Bit (andB (neq (sPc {x}SF) {L(0x11e032)}) (andB (neq (sR {x}SF (n1 nz)) {L(500)}) (andB (neq (sR {x}SF (n1 (n1 (n1 nz)))) {L(0x600060)}) (andB (bsEqB (sSt {x}SF) busStores) (andB (bsNullB (sPr {x}SF)) (notB (scOutSome (sOut {x}SF)))))))) yes := eq_refl yes')
REGV={0:0,1:500,3:0x11,7:0x600060}
rc='yes'
for q in range(15,-1,-1): rc=f'(andB (neq (sR {x}SF {L(q)}) {L(REGV.get(q,0xdeadbeef00000001+q))}) {rc})'
o.append(f'theorem {x}_regs : Eq Bit (andB (andB (sZf {x}SF) (andB (notB (sDf {x}SF)) (notB (sIe {x}SF)))) {rc}) yes := eq_refl yes')
# RAM
ERASED=set()
for a in stores:
    for j in range(8): ERASED.add(a+j)
def pfF(a):
    if a==0xfffff: return (0x5a,8)
    if a in ERASED: return (0,0)
    return FORMS.get(a,bN(byte(a)))
def imF(a): return bN(byte(a))
W8=['zero','one','two','three','four','five','six','seven']
def wpin(tag,Mm,Pm,VRm,MEm,a,F):
    aN=f'{x}{tag}a'; o.append(f'def {aN} : N := {L(a)}')
    for j in range(8):
        o.append(f'def {x}{tag}c{j} : N := {L(a+j)}')
        o.append(f'theorem {x}{tag}k{j} : Eq Nat (val (nadd {aN} (ofU {W8[j]}))) (val {x}{tag}c{j}) := neq_sound (nadd {aN} (ofU {W8[j]})) {x}{tag}c{j} (eq_refl yes)')
    ev=F(a+7)
    for j in range(6,-1,-1): ev=nadd(F(a+j),shl8(ev))
    e=f'{x}{tag}e'; o.append(f'def {e} : N := {LN(ev)}')
    cs=' '.join(f'{x}{tag}c{j}' for j in range(8)); ks=' '.join(f'{x}{tag}k{j}' for j in range(8)); ms=' '.join(f'({Pm} {x}{tag}c{j})' for j in range(8))
    r=f'@eq_trans N (bword {Pm} {aN}) (bvF8 {ms}) {e} (bw_pin {Pm} {VRm} {aN} {cs} {ks}) (eq_refl {e})'
    if MEm: r=f'@eq_trans N (bword {Mm} {aN}) (bword {Pm} {aN}) {e} (me_word {Mm} {Pm} {MEm} {aN}) ({r})'
    o.append(f'theorem {x}{tag}w : Eq N (bword {Mm} {aN}) {e} := {r}')
    return e
PFv=VRp
nxt_img=wpin('Ln','busImage','busImage','vr_img',None,0x600060,imF)
nxt_end=wpin('Fn',f'{x}MF',f'{x}PF',PFv,f'{x}_meF',0x600060,pfF)
o.append(f'theorem {x}_next : Eq Bit (andB (neq {nxt_end} {nxt_img}) (notB (neq {nxt_img} nz))) yes := eq_refl yes')
for j,a in enumerate(stores[:12]):
    ei=wpin(f'Li{j}','busImage','busImage','vr_img',None,a,imF)
    o.append(f'theorem {x}_dirty{j} : Eq Bit (neq {ei} nz) no := eq_refl no')
for j,a in enumerate(stores):
    ef=wpin(f'Fs{j}',f'{x}MF',f'{x}PF',PFv,f'{x}_meF',a,pfF)
    o.append(f'theorem {x}_zero{j} : Eq Bit (neq {ef} nz) yes := eq_refl yes')
o.append(f'def {x}Ra : N := {L(0xfffff)}')
o.append(f'theorem {x}_ram : Eq Bit (neq ({x}MF {x}Ra) {L(0x5a)}) yes := @eq_subst N ({x}PF {x}Ra) ({x}MF {x}Ra) (fun (z : N) => Eq Bit (neq z {L(0x5a)}) yes) (@eq_symm N ({x}MF {x}Ra) ({x}PF {x}Ra) ({x}_meF {x}Ra)) (eq_refl yes)')

open(out,'w').write('\n'.join(o)+'\n')
