import sys,re,os
src,prefix,lim=sys.argv[1],sys.argv[2],int(sys.argv[3])
lines=open(src).read().split('\n')
hdr_imp=lines[0]; body=lines[1:]
# group into decls (a decl starts with def/theorem; continuation lines attach)
decls=[]
for l in body:
    if re.match(r'(def|theorem) ',l) or not decls: decls.append(l)
    else: decls[-1]+='\n'+l
chunks=[[]]; size=0
for d in decls:
    if size+len(d)>lim and chunks[-1]: chunks.append([]); size=0
    chunks[-1].append(d); size+=len(d)+1
names=[]
for i,c in enumerate(chunks):
    nm=f'{prefix}{i}'; imp=hdr_imp if i==0 else f'import {names[-1]}'
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','FormLang',nm+'.form'),'w').write(imp+'\n'+'\n'.join(c)+'\n'); names.append(nm)
print(' '.join(names))
