import re
def tok(s): return re.findall(r'\(|\)|=>|:|[^\s():]+',s)
def parse(ts,i=0):
    # returns node,i ; node = list (application/group) or str
    if ts[i]=='(':
        i+=1; out=[]
        while ts[i]!=')':
            if ts[i]=='fun':
                # fun (x : T) ... => body  (body extends to group end)
                i+=1; bs=[]
                while ts[i]=='(':
                    j=ts.index(')',i); bs.append(' '.join(ts[i+1:j])); i=j+1
                assert ts[i]=='=>'; i+=1
                body=[]
                while ts[i]!=')':
                    n,i=parse(ts,i); body.append(n)
                out.append(('fun',bs,body if len(body)>1 else body[0])); continue
            n,i=parse(ts,i); out.append(n)
        return out,i+1
    return ts[i],i+1
def nval(n):
    # binary N literal -> int or None
    if n=='nz': return 0
    if isinstance(n,list) and len(n)==2 and n[0] in('n0','n1'):
        v=nval(n[1]); 
        return None if v is None else 2*v+(n[0]=='n1')
    return None
def show(n):
    if isinstance(n,str): return n
    if isinstance(n,tuple): return 'fun %s => %s'%(' '.join('(%s)'%b for b in n[1]),show(n[2]))
    v=nval(n)
    if v is not None: return '#%d'%v
    if len(n)==2 and n[0]=='val' and nval(n[1]) is not None: return '%d'%nval(n[1])
    return '('+' '.join(show(x) for x in n)+')'
def emit(n):
    if isinstance(n,str): return n
    if isinstance(n,tuple): return '(fun %s => %s)'%(' '.join('(%s)'%b for b in n[1]),emit(n[2]))
    return '('+' '.join(emit(x) for x in n)+')'
