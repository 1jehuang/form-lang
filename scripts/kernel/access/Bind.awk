# Inputs: original units, then complete native shapes for CheckedKernel,
# InstalledPort, all applications and every ProviderN. Frame.awk
# resolved globals to names within each *successful* checker invocation.
# This is an exact syntactic use of application, not a conversion checker.
# Any two occurrences of a name must have the same declaration, including
# kind and body, recursively. Family order matters to native recursors.
function extra(job,name,predicate) {
    jobs[++roots]=job; exportName[roots]=name
    piece(name,predicate)
}
function piece(name,predicate) {
    parts[++pieces]=name
    domainOf[name]="@Slab [ @GePort v1 * [ " predicate
}
function add(job,applied,consumer,predicate) {
    jobs[++roots]=job; names[roots]=applied; check[roots]=consumer; goal[roots]=predicate
}
BEGIN {
    roots=2; jobs[1]="CheckedKernel"; jobs[2]="InstalledPort"
    add("Admission","installedImage","installedKernel","WholeKernel")
    add("Tables","installedTables","installedReset","RxPrepared")
    apps=roots
    piece("installedKernel","@WholeKernel v2 * ] ]")
    piece("installedReset","@RxPrepared v2 * ] ]")
    extra("Start","installedEntry","@EfStarted v2 * ] ]")
    extra("Dispatch","installedDispatch","@EwInstalled v2 * [ @WdInstalled v3 * ] ] ]")
    extra("Bare","installedPure","@VrExtent v2 * [ @VrInstalled v3 * ] ] ]")
    extra("Limit","installedLimit","@PjLeaf v2 * [ @PjInstalled v3 * ] ] ]")
    extra("Bytes","installedBytes","@BnLeaf v2 * [ @PjInstalled v3 * [ @WdInstalled v4 * [ @BtInstalled v5 * ] ] ] ] ]")
    extra("Chart","installedChart","@TpLeaf v2 * [ @BnLeaf v3 * [ @PjInstalled v4 * [ @TcInstalled v5 * ] ] ] ] ]")
    extra("Trail","installedTrail","@TcInstalled v2 * [ @WdInstalled v3 * [ @BtInstalled v4 * [ @TrInstalled v5 * ] ] ] ] ]")
    extra("Fleet","installedFleet","@FlLeaf v2 * [ @FlInstalled v3 * ] ] ]")
    extra("Flight","installedFlight","@FlInstalled v2 * [ @TrInstalled v3 * [ @FbInstalled v4 * ] ] ] ]")
    extra("Crate","installedCrate","@DjLeaf v2 * [ @DjPrepared v3 * ] ] ]")
    extra("Dock","installedDock","@DjLeaf v2 * [ @TpLeaf v3 * [ @DjPrepared v4 * [ @DjInstalled v5 * ] ] ] ] ]")
    extra("Draw","installedDraw","@DjInstalled v2 * [ @FbInstalled v3 * [ @DrInstalled v4 * ] ] ] ]")
    extra("Bridge","installedHandoff","@EfStarted v2 * [ @WdInstalled v3 * [ @WkBegan v4 * ] ] ] ]")
    jobs[++roots]="Syntax"; syntax=roots
    jobs[++roots]="Atlas"; atlas=roots
    receipts=5; unit[1]=402; unit[2]=5209; unit[3]=5643; unit[4]=6109; unit[5]=100074
    ticket[402]="DjRaw"; ticket[5209]="DjMasks"; ticket[5643]="DjEntry"; ticket[6109]="DjPolicy"; ticket[100074]="DjTake"
    for (i=1;i<=receipts;i++) jobs[++roots]="Receipt" unit[i]
    jobs[++roots]="Shore"; shore=roots
    jobs[++roots]="Whole"
    windows=6; site[1]=402; site[2]=862; site[3]=5643; site[4]=6109; site[5]=7497; site[6]=7971
    label[402]="FlRaw"; label[862]="EwBoot"; label[5643]="FlWalk"; label[6109]="FlFill"; label[7497]="TpPages"; label[7971]="BnOk"
}
function fail(why) {
    failed=1
    print "kernel binding: " why > "/dev/stderr"
    exit 1
}
function familyEnd() {
    if (family=="") return
    if (family in groups && groups[family]!=members) fail("changed family " family)
    groups[family]=members
    family=members=""
}
function typeOf(name,   pos) {
    if (!(name in decl)) fail("missing " name)
    pos=index(decl[name]," : ")
    if (!pos) fail("untyped " name)
    return substr(decl[name],1,pos-1)
}
function tree(lo,hi,applied,shift,   mid) {
    if (lo==hi) return applied ? "@imBlock" ids[lo] : "v" (2*n+1-lo+shift)
    mid=int((lo+hi)/2)
    return "@slabPair " tree(lo,mid,applied,shift) " * " tree(mid+1,hi,applied,shift) " *"
}
function domain(i,actual,   id,v) {
    id=ids[i]
    v=actual ? "@imBlock" id : "v" n
    return (i==1?"@GeFirst ":"@SlabHas ") v " * @sites" id " * @octets" id " *"
}
function application(applied,consumer,predicate,    i,inputs,args,closed,wrapped,t,body) {
    # Under the proof binders each successive slab argument is exactly
    # n locals out. Below *all* 2n binders, the first slab is v(2n).
    for (i=1;i<=n;i++) inputs=inputs "@Slab [ "
    for (i=1;i<=n;i++) inputs=inputs domain(i,0) " [ "
    for (i=2*n;i>0;i--) {
        args=args " v" i " *"
        closed=closed " ]"
        wrapped=wrapped " }"
    }
    t=tree(1,n,0)
    if (typeOf("admittedPort")!="admittedPort T " inputs "@GePort " t " *" closed) fail("wrong port type")
    if (typeOf(consumer)!=consumer " T @Slab [ @GePort v1 * [ @" predicate " v2 * ] ]") fail("wrong kernel type " consumer)
    if (typeOf(applied)!=applied " T " inputs "@" predicate " " t " *" closed) fail("wrong application type " applied)
    body=inputs "@" consumer " " t " * @admittedPort" args " *" wrapped
    if (substr(decl[applied],index(decl[applied]," : ")+3)!=body) fail("wrong application spine " applied)
}
# admittedSyntax has one precise dependent proof per provider. Its
# conclusion names the same tree as the checked port, not a second
# independently selected program. Form has checked the complete body.
function grammar(    i,u,closeT) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    for (i=1;i<=n;i++) u=u "@VrSlot" ids[i] " v" n " * [ "
    for (i=1;i<=2*n;i++) closeT=closeT " ]"
    if (typeOf("admittedSyntax")!="admittedSyntax T " u "@VrExtent " tree(1,n,0,0) " *" closeT) fail("wrong decoder application")
}
# Give the window composer the identical checked code leaves, measures
# and one exact slice proof for each participating provider. Its result
# and the separately checked physical grammar target the same tree.
function atlasProof(theorem,book,count,order,labels,   i,id,u,closeT) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    for (i=1;i<=n;i++) u=u domain(i,0) " [ "
    for (i=1;i<=count;i++) {
        id=order[i]
        if (!(id in pos)) fail("no window " id)
        u=u "@" labels[id] " v" (2*n+i-pos[id]) " * [ "
    }
    for (i=1;i<=2*n+count;i++) closeT=closeT " ]"
    if (typeOf(theorem)!=theorem " T " u "@" book " " tree(1,n,0,count) " *" closeT) fail("wrong window application")
}
# The native Whole theorem calls publishedOS with the port derived
# from its own leaves, then the window book, the grammar and all proofs.
function combined(    i,k,d,t,u,e,core,h,closeT,closeB,args,body,pk,closeP) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    for (i=1;i<=n;i++) u=u domain(i,0) " [ "
    u=u "@FlBook " tree(1,n,0,0) " * [ @DjLeaf " tree(1,n,0,1) " * [ @VrExtent " tree(1,n,0,2) " * [ "
    pk=5+pieces; k=3+pieces
    for (i=1;i<=pieces;i++) {
        h=parts[i]; d=domainOf[h]
        if (typeOf(h)!=h " T " d) fail("wrong kernel type " h)
        core=core d " [ "
    }
    for (i=k;i>0;i--) {
        closeT=closeT " ]"
        closeB=closeB " }"
    }
    for (i=pk;i>0;i--) closeP=closeP " ]"
    e="@Slab [ @GePort v1 * [ @FlBook v2 * [ @DjLeaf v3 * [ @VrExtent v4 * [ " core "@WholeOS v" pk " *" closeP
    if (typeOf("publishedOS")!="publishedOS T " e) fail("wrong OS type")
    u=u core
    for (i=2*n;i>0;i--) {
        args=args " v" (i+k) " *"
        closeT=closeT " ]"
        closeB=closeB " }"
    }
    t=tree(1,n,0,k)
    if (typeOf("installedOS")!="installedOS T " u "@WholeOS " t " *" closeT) fail("wrong OS application type")
    body=u "@publishedOS " t " * @admittedPort" args " *"
    for (i=k;i>0;i--) body=body " v" i " *"
    if (substr(decl["installedOS"],index(decl["installedOS"]," : ")+3)!=body closeB) fail("wrong OS application spine")
}
function finish(   i,id,w) {
    familyEnd()
    if (!job) return
    if (job==1) {
        if (found["installedKernel"]!=job) fail("missing kernel")
    } else if (job==2) {
        if (found["admittedPort"]!=job) fail("missing port")
    } else if (job<=apps) {
        if (found[names[job]]!=job || found["admittedPort"]!=job || found[check[job]]!=job) fail("unjoined application " names[job])
        application(names[job],check[job],goal[job])
    } else if (job==syntax) {
        if (found["admittedSyntax"]!=job) fail("missing physical proof")
        grammar()
    } else if (job==atlas) {
        if (found["admittedWindows"]!=job) fail("missing windows")
        atlasProof("admittedWindows","FlBook",windows,site,label)
    } else if (job==shore) {
        if (found["admittedDock"]!=job) fail("missing dock")
        atlasProof("admittedDock","DjLeaf",receipts,unit,ticket)
    } else if (job>atlas && job<shore) {
        id=unit[job-atlas]; w="djPort" id
        if (found["imBlock" id]!=job || found[w]!=job) fail("missing receipt " id)
        if (typeOf(w)!=w " T @" ticket[id] " @imBlock" id " *") fail("wrong receipt " id)
    } else if (job<roots) {
        if (found[exportName[job]]!=job) fail("missing " exportName[job])
    } else if (job==roots) {
        if (found["installedOS"]!=job || found["admittedPort"]!=job || found["publishedOS"]!=job) fail("missing OS application")
        combined()
    } else {
        i=job-roots; id=ids[i]
        w=i==1 ? "guFirst" : "imPort" id
        if (found["imBlock" id]!=job || found["imPort" id]!=job || found[w]!=job) fail("missing provider " id)
        # The proof type after substitution refers to the provider's
        # *own* slab and the sizes used by the matched consumer above.
        if (typeOf("imBlock" id)!="imBlock" id " D @Slab") fail("not a slab " id)
        if (typeOf(w)!=w " T " domain(i,1)) fail("wrong proof argument " w)
        if (found["vrBlock" id]!=job || typeOf("vrBlock" id)!="vrBlock" id " T @VrSlot" id " @imBlock" id " *") fail("wrong physical provider " id)
        if (id in label) {
            if (found["ewPort" id]!=job) fail("missing window " id)
            if (typeOf("ewPort" id)!="ewPort" id " T @" label[id] " @imBlock" id " *") fail("wrong window " id)
        }
        value[i]="@imBlock" id
        proof[i]="@" w
    }
}
FILENAME==ARGV[1] {
    if (last) fail("extra unit")
    if ($0=="BoundWhole.form") {last=1; next}
    if ($0!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail("unit name")
    id=substr($0,10,length($0)-14)
    if (n ? id+0<=ids[n]+0 : id!="0") fail("unit order")
    ids[++n]=id; pos[id]=n
    next
}
FNR==1 {
    finish()
    if (!last || n<2 || n>=1024 || ++job>n+roots) fail("unit count")
    wanted=(job<=roots ? jobs[job] : "Provider" ids[job-roots])
    if (FILENAME!=wanted ".shape") fail("expected " wanted)
}
{
    name=$1
    if (found[name]==job) fail("duplicate " name)
    found[name]=job
    if (name in decl) {
        if (decl[name]!=$0) fail("incompatible declaration " name)
    } else {
        if (job==3 && name!="installedImage") fail("extra sliced declaration " name)
        decl[name]=$0
    }
    k=substr($0,length($0)-2)
    # A later module may declare a new %rec for an already closed
    # family. Compare these by their full declaration like any definition.
    if (k!="%11") familyEnd()
    if (k=="%10") family=members=name
    if (k=="%11") {
        if (!family) fail("orphan constructor " name)
        members=members " " name
    }
}
END {
    if (failed) exit 1
    finish()
    if (job!=n+roots) fail("incomplete kernel")
    # Fully saturated closed applications. All share the very same
    # concrete subjects, proof arguments and admittedPort term.
    for (j=3;j<=apps;j++) {
        printf "@%s",names[j]
        for (i=1;i<=n;i++) printf " %s *",value[i]
        for (i=1;i<=n;i++) printf " %s *",proof[i]
        print " : @" goal[j] " " tree(1,n,1) " *"
    }
    printf "@installedOS"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " @admittedWindows"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    for (i=1;i<=windows;i++) printf " @ewPort%s *",site[i]
    printf " * @admittedDock"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    for (i=1;i<=receipts;i++) printf " @djPort%s *",unit[i]
    printf " * @admittedSyntax"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " @vrBlock%s *",ids[i]
    printf " *"
    for (i=1;i<=pieces;i++) printf " @%s *",parts[i]
    print " : @WholeOS " tree(1,n,1) " *"
}
