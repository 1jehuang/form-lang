# One image per invocation. All arithmetic operands must be exact integers.
function elfNum(s,    i,n) {
    for (i=1;i<=length(s);i++) {
        n=n*16+index("0123456789abcdef",substr(s,i,1))-1
        if (n>=2^53) reject("ELF integer too large: " s)
    }
    return n
}
function elfGet(p,w,    s) {
    if (p<0 || p>elfSize-w) reject("short ELF field")
    while (w--) s=s elfByte[p+w]
    return elfNum(s)
}
function elfMap(k,    w,h,l,z,n,m,sh,end,p,t,f,o,a,b,c,g,i,j,prev,last,loads,stack,entry) {
    w=k?4:8; h=k?52:64; l=k?32:56; z=k?40:64
    n=elfGet(h-8,2); m=elfGet(h-4,2); sh=elfGet(24+2*w,w)
    end=h+l*n; entry=elfGet(24,w)
    if (elfGet(0,4)!=1179403647 || elfGet(4,4)!=65792+w/4 || elfGet(8,8) ||
        elfGet(16,2)!=2 || elfGet(18,2)!=(k?3:62) || elfGet(20,4)!=1 ||
        elfGet(24+w,w)!=h || elfGet(h-16,4) || elfGet(h-12,2)!=h || elfGet(h-10,2)!=l ||
        elfGet(h-6,2)!=z || !m || elfGet(h-2,2)>=m || sh<end || sh+z*m!=elfSize)
        reject("invalid ELF header or extent")
    for (p=h;p<end;p+=l) {
        t=elfGet(p,4); f=elfGet(p+(k?24:4),4)
        o=elfGet(p+w,w); a=elfGet(p+2*w,w)
        b=elfGet(p+4*w,w); c=elfGet(p+5*w,w); g=elfGet(p+l-w,w)
        if (o>sh-b || a>(k?4194304:2^47-4096)-c || b>c || elfGet(p+3*w,w)!=a)
            reject("invalid ELF segment extent")
        if (t==4 || t==1685382483) {
            if (f!=4) reject("invalid ELF note permissions")
            continue
        }
        if (t==1685382481) {
            if (stack++ || f!=6 || b || c) reject("invalid GNU stack")
            continue
        }
        if (t!=1 || !c || a%4096 || o%4096 || a<prev || (b && o<last) ||
            (g!=4096 && !(g==16384 && f==5 && o==g && a%g==0)))
            reject("unsupported or overlapping ELF mapping")
        prev=a+c; if (b) last=o+b
        loads++
        if (loads==1 && f==4 && !o && b==end && c==b) {
            elfHead=a; elfEnd=prev
            continue
        }
        if (loads==2 && f==5 && b==c && o==g) {
            textLo=a; textHi=prev
            for (i=0;i<b;i++) octet[a+i]=elfByte[o+i]
        } else if (loads==3 && f==4 && b==c) {
            elfRO=a; elfLimit=prev; elfDelta=o-a
        } else if (loads==4 && f==6 && (k || !b)) {
            elfRW=a; elfZero=a+b; elfStop=prev; elfData=o-a
        } else reject("invalid ELF load permissions or layout")
    }
    if (!stack || loads<(k?4:3) || entry<textLo || entry>=textHi) reject("incomplete ELF map or bad entry")
    elfEntry=entry
}
function image(dump,names,kernel,    r,line,x,i,n,count) {
    if (elfReady) reject("multiple ELF images")
    elfSize=0
    while ((r=(getline line < dump))>0) {
        n=split(line,x," ")
        for (i=1;i<=n;i++) {
            if (x[i]!~/^[0-9a-f][0-9a-f]$/) reject("invalid od byte")
            elfByte[elfSize++]=x[i] ""
        }
    }
    close(dump)
    if (r<0) reject("cannot read ELF dump")
    elfMap(kernel)
    while ((r=(getline line < names))>0) {
        if (split(line,x," ")!=3 || x[1]!~/^[0-9a-f]+$/ || length(x[1])>(kernel?8:16) ||
            x[2]!~/^[a-zA-Z]$/ || x[2]=="U") reject("invalid nm record: " line)
        if (x[2]=="N") continue
        if (x[3] in sym) reject("ambiguous symbol: " x[3])
        sym[x[3]]=elfNum(x[1]); count++
    }
    close(names)
    if (r<0 || !count || !("_start" in sym) || sym["_start"]!=elfEntry) reject("bad ELF symbol input or entry")
    for (i=1;i<256;i++) elfHex[sprintf("%c",i)]=sprintf("%02x",i)
    elfReady=1
}
function globalvar(name,kind,value,    a,n,i,ch) {
    if (!elfReady || !(name in sym)) reject("missing global: " name)
    a=sym[name]
    if (kind=="space") {
        if (value!~/^[0-9]+$/ || value+0<=0 || a%4096 || a<elfZero || value+0>elfStop-a)
            reject("invalid zero storage: " name)
    } else if (kind=="string") {
        n=length(value)
        if (a<elfRO || a>=elfLimit-n || ("h" elfByte[a+elfDelta+n])!="h00") reject("invalid string extent: " name)
        for (i=0;i<n;i++) {
            ch=substr(value,i+1,1)
            if (("h" elfByte[a+elfDelta+i])!=("h" elfHex[ch])) reject("string mismatch: " name)
        }
    } else reject("unknown global kind: " kind)
    layoutGlobal(name,kind,value)
    globalAddress[name]=a
    return 1
}
