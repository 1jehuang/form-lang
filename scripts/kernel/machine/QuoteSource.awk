# Source operand quotation only. Call once per artifact, LC_ALL=C.
function sources(dir,roots,    a,n,i,k) {
    n = split(roots,a," ")
    if (!n || dir !~ /^\//) reject("source inventory")
    for (i=1;i<=n;i++) {
        for (k in srcSeen) delete srcSeen[k]
        for (k in srcConst) delete srcConst[k]
        for (k in srcNames) delete srcNames[k]
        unit=a[i]
        srcVisit(dir,unit,1)
    }
}

# KernelSource.closure: read each file once per unit, expand imports first.
function srcVisit(dir,name,root,    path,r,line,lines,n,i,t,m) {
    if (name !~ /^[A-Za-z][A-Za-z0-9_]*$/ || srcSeen[name]==1) reject("bad import " name)
    if (srcSeen[name]==2) return
    srcSeen[name]=1
    path=dir "/" name ".form"
    while ((r=(getline line < path))>0) {
        lines[++n]=line
        m=split(line,t," ")
        if (t[1]=="import") {
            if (m!=2) reject("import in " path)
            srcVisit(dir,t[2],0)
        }
    }
    close(path)
    if (r<0) reject("cannot read " path)
    srcProcess(lines,n,name,root)
    srcSeen[name]=2
}

function srcClean(line,plain,    i,c,q) {
    if (!plain) sub(/#.*/,"",line)
    else {
        for (i=1;i<=length(line);i++) {
            c=substr(line,i,1)
            if (c=="\"") q=!q
            if (c=="#" && !q) { line=substr(line,1,i-1); break }
        }
        sub(/^[ \t\r]+/,"",line)
    }
    sub(/[ \t\r]+$/,"",line)
    return line
}

function srcProcess(lines,n,name,root,    plain,i,s,pending,sys,t,m,rows,count) {
    plain=root
    for (i=1;i<=n;i++) {
        s=srcClean(lines[i],plain)
        if (s=="") continue
        if (plain) {
            m=split(s,t," ")
            if (!sys) {
                if (t[1]=="import" && m==2) continue
                if (name=="BuildHost" || name=="Build") {
                    if (roots!="BuildHost Build" || s!="system implements BuilderProfile")
                        reject("unverified builder or wrong order " name)
                } else if (s!="system" && s!="system implements HostProfile") reject("missing system " name)
                sys=1
            } else if (t[2]!="=" && t[1]~/^(policy|dispatch|word|layout|bitlayout|mask)$/) srcDecl(s)
            else rows[++count]=s
        } else if (sys) {
            sub(/^[ \t]+/,"",s)
            rows[++count]=s
        } else if (s~/^[ \t]/) pending=pending " " s
        else {
            srcDecl(pending)
            pending=""
            if (s=="system implements Architecture") sys=1
            else pending=s
        }
    }
    srcDecl(pending)
    if (!!sys!=root) reject("unexpected system status " name)
    if (root) srcExec(rows,count)
}

function srcLit(x) { return (x in srcConst) ? srcConst[x] : number64(x) }
function srcVal(x) { return (x in srcSlot) ? srcSlot[x] : srcLit(x) }
function srcConstant(t,n) {
    if (n==3) srcConst[t[2]]=srcLit(t[3])
    else if (n==5 && t[4]~/^[&|^]$/) srcConst[t[2]]=bit64(srcLit(t[3]),t[4],srcLit(t[5]))
    else reject("bad constant " t[2])
}
function srcBegin(name,    k) {
    if (name in srcNames) reject("duplicate procedure " name)
    srcNames[name]=1
    for (k in srcSlot) delete srcSlot[k]
    srcCount=0
}
function srcAdd(x) {
    if (x in srcSlot || srcCount>=120) reject("invalid local " x)
    srcSlot[x]="s" srcCount++
}
function srcEnter(name,arity) {
    if (arity>6) reject("arity " name)
    row("enter " name " " arity " " srcCount)
}
function srcStatement(s,    t,n,d,x,i,out) {
    n=split(s,t," ")
    x=t[1]
    if (t[2]=="=") {
        if (!(x in srcSlot)) reject("destination " x)
        d=srcSlot[x]
        if (t[3]=="call" && n>=4) i=4
        else if (t[3]=="addr" && n==4) row("addr " d " " t[4])
        else if (n==3) row("assign " d " " srcVal(t[3]))
        else if (t[3]~/^load/) {
            if (t[3]!~/^load(8|16|32|64)$/ || n<4 || n>5) reject(s)
            row("load " d " " substr(t[3],5) " " srcVal(t[4]) " " (n==5 ? srcLit(t[5]) : "h0000000000000000"))
        } else if (n==5 && t[4]~/^([-+*\/%&|^]|-%|<<|>>)$/) row("binary " d " " t[4] " " srcVal(t[3]) " " srcVal(t[5]))
        else reject(s)
    } else if (x=="return" && n==2) row("leave " srcVal(t[2]))
    else if (x=="goto" && n==2) row("jump " t[2])
    else if (x=="if" && n==6 && t[5]=="goto" && t[3]~/^(==|!=|[<>]=?)$/) row("branch " t[3] " " srcVal(t[2]) " " srcVal(t[4]) " " t[6])
    else if (x=="call" && n>=2) i=2
    else if (x~/^store(8|16|32|64)$/ && (n==3 || n==4)) row("store " substr(x,6) " " srcVal(t[2]) " " srcVal(t[3]) " " (n==4 ? srcLit(t[4]) : "h0000000000000000"))
    else if (n==1 && x~/.:$/) row("mark " substr(x,1,length(x)-1))
    else reject(s)
    if (i) {
        out="call " t[i]
        while (++i<=n) out=out " " srcVal(t[i])
        row(out)
        if (d!="") row("capture " d)
    }
}

function srcExec(rows,count,    i,s,n,t,f,body,j,a,q,label,arity) {
    for (i=1;i<=count;i++) {
        s=rows[i]
        n=split(s,t," ")
        if (f!="") {
            if (s=="end") {
                if (!body) reject("empty procedure " f)
                f=""
            } else if (t[1]=="local") {
                if (body || n<2) reject(s)
                for (j=2;j<=n;j++) srcAdd(t[j])
            } else {
                if (!body++) srcEnter(f,a)
                srcStatement(s)
            }
        } else if (t[1]=="proc" && n>=2) {
            f=t[2]; a=n-2; body=0
            srcBegin(f)
            for (j=3;j<=n;j++) srcAdd(t[j])
        } else if (t[1]=="const") srcConstant(t,n)
        else if (t[1]=="space" && n==3) globalvar(t[2],"space",srcDecimal(number64(t[3])))
        else if (t[1]=="string" && n>=2) {
            if (index(t[2],"\"") || split(s,q,/"/)!=3 || q[3]!="" || index(q[2],"\\") || split(q[1],t," ")!=2) reject(s)
            globalvar(t[2],"string",q[2])
        } else if (t[1]=="machine" && n>=2) {
            gap=1
            if (n==2 && t[2]~/^[A-Za-z_][A-Za-z_0-9]*:$/) anchor(substr(t[2],1,length(t[2])-1))
            if (n==2 && t[2]~/^fk_[0-9]+_[A-Za-z0-9_]+:$/) {
                label=t[2]; split(label,q,/_/); arity=q[2]
                sub(/^fk_[0-9]+_/,"",label); sub(/:$/,"",label)
                if (label in srcNames) reject("duplicate helper " label)
                srcNames[label]=1
                sub(/^0+/,"",arity)
                raw(label,arity=="" ? "0" : arity)
            }
        } else reject(s)
    }
    if (f!="") reject("missing end " f)
}

# Never coerce a complete word to an awk number.
function srcDigit(c) { return index("0123456789abcdef",c)-1 }
function srcDecimal(h,    i,j,v,d,out) {
    d="0"
    for (i=2;i<=17;i++) {
        v=srcDigit(substr(h,i,1)); out=""
        for (j=length(d);j;j--) {
            v+=16*substr(d,j,1)
            out=(v%10) out
            v=int(v/10)
        }
        d=(v ? v : "") out
    }
    return d
}
function srcSmall(s,max,    v) {
    v=srcDecimal(number64(s))+0
    if (v>max) reject("out of range " s)
    return v
}
function srcAdvance(h,v,    j,out) {
    for (j=17;j>1;j--) {
        v+=srcDigit(substr(h,j,1))
        out=substr("0123456789abcdef",1+v%16,1) out
        v=int(v/16)
    }
    return "h" out
}
function srcAlign(h,w) { return srcAdvance(h,(w-srcDigit(substr(h,17))%w)%w) }
function srcLayout(name,bits,pos,r,n,    i,t,w,k,align,b) {
    align=1
    for (i=1;i<=n;i++) {
        if (split(r[i],t," ")!=3 || t[2]!=":") reject(r[i])
        w=srcSmall(t[3],64)
        k=name "_" t[1]
        if (bits) {
            if (!w || b+w>64) reject(r[i])
            srcConst[k "_mask"]=mask64(b+0,w)
            srcConst[k "_width"]=number64(w)
            b+=w
        } else {
            if (w!=1 && w!=2 && w!=4 && w!=8) reject(r[i])
            pos=srcAlign(pos,w)
            if (w>align) align=w
        }
        srcConst[k]=pos
        pos=srcAdvance(pos,w)
    }
    srcConst[name "_size"]=srcAlign(pos,align)
}
function srcPolicy(name,r,n,    i,t,h) {
    h=number64(0)
    for (i=1;i<=n;i++) {
        if (split(r[i],t," ")!=1) reject(r[i])
        h=bit64(h,"|",mask64(srcSmall(t[1],63),1))
    }
    srcBegin(name); srcAdd("arg"); srcAdd("mask"); srcEnter(name,1)
    srcStatement("if arg >= 64 goto miss")
    srcStatement("mask = " srcDecimal(h))
    srcStatement("mask = mask >> arg")
    srcStatement("mask = mask & 1")
    srcStatement("return mask")
    srcStatement("miss:")
    srcStatement("return 0")
}
function srcDispatch(name,r,n,    i,j,m,k,t,bytes,out) {
    srcConst[name "_Miss"]=number64(0)
    for (i=1;i<=n;i++) {
        m=split(r[i],t," ")
        if (m<3 || t[2]!=":" || i>40) reject(r[i])
        srcConst[name "_" t[1]]=number64(i)
        for (j=3;j<=m;j++) {
            k=srcSmall(t[j],511)
            if (k in bytes) reject("duplicate dispatch key " k)
            bytes[k]=i
        }
    }
    for (i=0;i<512;i++) out=out sprintf("%c",48+bytes[i])
    globalvar(name "_Table","string",out)
    srcBegin(name); srcAdd("arg"); srcAdd("ptr"); srcEnter(name,1)
    srcStatement("if arg >= 512 goto miss")
    srcStatement("ptr = addr " name "_Table")
    srcStatement("ptr = ptr + arg")
    srcStatement("ptr = load8 ptr")
    srcStatement("ptr = ptr - 48")
    srcStatement("return ptr")
    srcStatement("miss:")
    srcStatement("return 0")
}
function srcDecl(s,    t,n,k,name,i,p,r,m,u) {
    n=split(s,t," ")
    if (!n) return
    if (n<2) reject(s)
    k=t[1]; name=t[2]
    if (k~/^(def|theorem|inductive|structure|import)$/) return
    if (k=="mask") { srcConstant(t,n); return }
    for (p=3;p<=n && t[p]!="where";p++);
    if (p>=n) reject(s)
    s=t[p+1]
    for (i=p+2;i<=n;i++) {
        if (t[i]=="where") reject(s)
        s=s " " t[i]
    }
    m=split(s,r,/;/)
    if (k=="layout" && (p==3 || (p==5 && t[3]=="at"))) srcLayout(name,0,number64(p==3 ? "0" : t[4]),r,m)
    else if (k=="bitlayout" && p==3) srcLayout(name,1,number64(0),r,m)
    else if (k=="policy" && (p==3 || (p==5 && t[3]=="within"))) srcPolicy(name,r,m)
    else if (k=="dispatch" && p==3) srcDispatch(name,r,m)
    else if (k=="word") {
        srcBegin(name)
        for (i=3;i<p;i++) srcAdd(t[i])
        for (i=1;i<m;i++) {
            if (split(r[i],u," ")<2 || u[2]!="=") reject(r[i])
            srcAdd(u[1])
        }
        if (!split(r[m],u," ") || u[1]!="return") reject(s)
        srcEnter(name,p-3)
        for (i=1;i<=m;i++) srcStatement(r[i])
    } else reject("bad declaration " k " " name)
}
