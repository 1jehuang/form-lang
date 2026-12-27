# LC_ALL=C. Inputs: authenticated Architecture, work ledger and model.
function bad(s){failed=1; print "guard linkage: " s > "/dev/stderr"; exit 1}
function hex(s, i,n){
 if(s !~ /^[0-9a-f]+$/ || length(s)>8) bad("hex " s)
 for(i=1;i<=length(s);i++) n=n*16+index("0123456789abcdef",substr(s,i,1))-1
 return n
}
# Parse source names into frame offsets independently of the binary.
# The work ledger numbers the prologue as row 0, then procedures from 1.
function readmod(m, path,line,a,n,p,r,i,j,res){
 path=src "/" m ".form"
 while((res=getline line < path)>0){
  sub(/#.*/,"",line); n=split(line,a," "); if(!n) continue
  if(a[1]=="proc"){
   p=a[2]; r=0; j=3
   if(owner[p]) bad("duplicate " p)
   owner[p]=m; arity[p]=n-2
  } else if(a[1]=="end"){p=""; continue}
  else if(p && a[1]=="local") j=2
  else {
   if(p){
    r++; text[p,r]=line
    if(n==1 && a[1] ~ /:$/){
     i=substr(a[1],1,length(a[1])-1)
     if(label[p,i]) bad("duplicate label " p)
     label[p,i]=r
    }
   }
   for(i=1;i<n;i++) if(a[i]=="call" && a[i+1]=="userOk"){
    if(!p || i!=3 || n!=7 || a[2]!="=") bad(line)
    probe[p,r]=1; total++; if(!caller[p]++) callers++; if(!used[m]++) modules++
   }
   continue
  }
  for(i=j;i<=n;i++){
   if(slot[p,a[i]]) bad("duplicate slot " p)
   slot[p,a[i]]=8*(++slots[p])
  }
 }
 close(path); if(res<0) bad(path)
}
function loc(p,x){if(!slot[p,x]) bad(p " slot " x); return slot[p,x]}
function number(x){return x ~ /^(0x[0-9a-f]+|[0-9]+)$/}
function val(p,x){return number(x)?(x~/^0x/?hex(substr(x,3)):x+0):loc(p,x)}
function expect(p,r,ops,tags,args,flow, id,line){
 id=p SUBSEP r
 line="row " r " instructions=" (ops=="-"?0:length(ops)) flow " ops=" ops " effects=" tags
 if(w[id]!=line) bad(p " expected " line " got " w[id])
 wanted[id]=ops; effects[id]=tags; operands[id]=args
}
function dest(p,x, r){
 r=label[p,x]; if(!r) bad(p " label " x)
 expect(p,r,"-","-",""," next=" (r+1)); return r
}
# Accept a test of the very same result slot, with four explicitly
# enumerated exceptions: intervening store, address-space switch,
# shared guard label and a return forwarding the result unchanged.
function audit(p,r, a,b,x,y,z,v,f,g,t,n,u){
 if(owner[p]!=decl[p] || arity[p]!=argcP[p] || !allowed[p] || frame[p]!=16*int((slots[p]+1)/2)) bad("declaration " p " " frame[p] " " slots[p])
 split(text[p,r],a," "); v=a[1]; x=a[5]; y=a[6]; z=a[7]
 f=number(y); g=number(z); fixed+=f; dyn+=!g
 if(g && z!~/^[01]$/) bad("mode " z)
 expect(p,r,"S" (f?"W":"V") (g?"Z":"Y") "Cm","r" (f?"i":"r") (g?"i":"r") "cw",loc(p,x) " " val(p,y) " " val(p,z) " userOk " loc(p,v)," call=userOk next=" (r+1))
 r++
 if(p=="fsMeta" && v=="ok" && text[p,r]=="err = 14"){
  expect(p,r,"lm","iw","14 " loc(p,"err")," next=" (r+1)); r++
 } else if(p=="cloneCall" && v=="x" && text[p,r]=="call kSwitch old"){
  expect(p,r,"SC","rc",loc(p,"old") " kSwitch"," call=kSwitch next=" (r+1)); r++
 } else if(p=="ptySet" && v=="v" && (text[p,r]=="goto validated" || text[p,r]=="validated:")){
  t=dest(p,"validated")
  if(r!=t){
   if(t!=r+3 || text[p,r+1]!="extended:" || !probe[p,r+2]) bad("shared guard")
   expect(p,r,"H","j","@" t," branch=" t)
  }
  r=t+1
 } else if(p=="pollBuffer" && v=="ok" && text[p,r]=="return ok"){
  expect(p,r,"kOy","rlt",loc(p,v) " 0 0",""); returned++; return
 }
 n=split(text[p,r],b," ")
 if(n!=6 || b[1]!="if" || b[2]!=v || b[3]!~/^(==|!=)$/ || b[4]!~/^[01]$/ || b[5]!="goto") bad(p " guard " text[p,r])
 t=dest(p,b[6]); u=(b[3]=="=="?"I":"J")
 expect(p,r,"kcD" u,"riiq",loc(p,v) " " b[4] " 0 @" t," next=" (r+1) " branch=" t); tests++
}
FILENAME==ARGV[1]{
 if($1=="module"){
  m=$2; if(m!~/^[A-Za-z][A-Za-z0-9_]*$/ || seen[m]++) bad(m)
  readmod(m)
 }
 if($1=="proc"){
  if(decl[$2]) bad($2)
  decl[$2]=m; argcP[$2]=$3
  for(i=5;i<=NF;i++) if($i=="userOk") allowed[$2]++
 }
 next
}
FILENAME==ARGV[2]{
 if($1=="raw" && $2=="kSwitch"){if(raw++ || $4!~/^pc=[0-9]+$/) bad($0); pc=substr($4,4)}
 if($1=="work"){
  p=$2; if(ledger[p]++ || $4!~/^local_frame_bytes=[0-9]+$/) bad($0)
  frame[p]=substr($4,19)+0
 }
 if($1=="row"){
  id=p SUBSEP $2
  if($2!=rows[p]++ || $3!~/^instructions=[0-9]+$/) bad($0)
  if(($0~/ call=userOk( |$)/)!=(id in probe)) bad(p " " $0)
  if(caller[p] || p=="userOk"){
   w[id]=$0; width[id]=substr($3,14)+0; offset[id]=size[p]+0; size[p]+=width[id]
  }
 }
 next
}
FILENAME==ARGV[3] && FNR==1{
 for(p in allowed) if(!caller[p] || allowed[p]!=1) bad("unmatched declaration " p)
 for(id in probe){split(id,h,SUBSEP); audit(h[1],h[2]+0)}
}
FILENAME==ARGV[3] && $1=="site"{
 if(NF!=10 || $2!=count++) bad($0)
 p=$9; id=p SUBSEP $10
 if(p=="@raw" && $10==pc && $4=="-"){if(found++) bad($0); sw=$2}
 if($4=="C" || $5=="c") calls[$2]=hex($6)
 if(!caller[p] && p!="userOk") next
 if(!(p in base)) base[p]=$2
 if(!(id in width) || $2!=base[p]+offset[id]+at[id]++ || at[id]>width[id] || $7!=frame[p]) bad($0)
 if(id in wanted) actual[$2]=$4 " " $5 " " hex($6)
 next
}
END{
 if(failed) exit 1
 if(!total || !raw || !found || !("userOk" in base) || argcP["userOk"]!=3) bad("missing inputs")
 for(id in width) if(width[id]!=at[id]+0) bad("model width " id)

 for(id in wanted){
  if(wanted[id]=="-") continue
  split(id,h,SUBSEP); p=h[1]; split(operands[id],a," ")
  for(i=1;i<=width[id];i++){
   ord=base[p]+offset[id]+i-1; arg=a[i]
   if(arg=="userOk"){arg=base[arg]; linked[ord]=1}
   else if(arg=="kSwitch") arg=sw
   else if(arg~/^@/){target=p SUBSEP substr(arg,2); if(offset[target]>=size[p]) bad(target); arg=base[p]+offset[target]}
   spec=substr(wanted[id],i,1) " " substr(effects[id],i,1) " " arg
   if(actual[ord]!=spec) bad(ord " expected " spec " got " actual[ord])
   out[ord]=ord " " p " " h[2] " " spec " " frame[p]
  }
 }
 for(i in calls) if(calls[i]==base["userOk"] && !linked[i]) bad("extra call " i)
 for(i=0;i<count;i++) if(i in out) print out[i]
 print total,callers,modules,fixed,total-fixed,dyn,returned,tests > "guard.coverage"
}
