# Inputs: original units, then complete native shapes for CheckedKernel,
# InstalledPort, all applications, guest providers, caller proofs and
# launcher providers. The second unit list comes via -v launcher. Frame.awk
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
    extra("Wash","installedWash","@WzLeaf v2 * [ @WzInstalled v3 * ] ] ]")
    extra("Spring","installedSpring","@WzInstalled v2 * [ @XqInstalled v3 * ] ] ]")
    extra("Bend","installedBend","@WzLeaf v2 * [ @BeInstalled v3 * ] ] ]")
    extra("Brook","installedBrook","@WzLeaf v2 * [ @BeInstalled v3 * [ @BgInstalled v4 * ] ] ] ]")
    extra("Bay","installedBay","@XqInstalled v2 * [ @BgInstalled v3 * [ @ByInstalled v4 * ] ] ] ]")
    extra("Wave","installedWave","@ByInstalled v2 * [ @DrInstalled v3 * [ @WvInstalled v4 * ] ] ] ]")
    extra("Hoist","installedHoist","@VrExtent v2 * [ @VrInstalled v3 * [ @WvInstalled v4 * [ @HqInstalled v5 * ] ] ] ] ]")
    extra("Quartz","installedQuartz","@HqInstalled v2 * [ @QjInstalled v3 * ] ] ]")
    extra("Jet","installedJet","@EwInstalled v2 * [ @JxViews v3 * [ @VrInstalled v4 * [ @HqInstalled v5 * [ @QjInstalled v6 * [ @JxInstalled v7 * ] ] ] ] ] ] ]")
    # A closed route proof over the shared, authenticated catalogue.
    jobs[++roots]="Routes"; exportName[roots]="jvCovered"
    parts[++pieces]="jvCovered"; domainOf["jvCovered"]="@JvRoute @jmAll * @jmAll *"
    jobs[++roots]="Kite"; exportName[roots]="krBundle"
    parts[++pieces]="krBundle"; domainOf["krBundle"]="@KrBundle"
    extra("Jetway","installedJetway","@WzLeaf v2 * [ @VrInstalled v3 * [ @JxInstalled v4 * [ @JvRoute @jmAll * @jmAll * [ @KrBundle [ @JwInstalled v7 * ] ] ] ] ] ] ]")
    jobs[++roots]="Kestrel"; exportName[roots]="kcBundle"
    parts[++pieces]="kcBundle"; domainOf["kcBundle"]="@KcBundle"
    extra("Keep","installedKeep","@HqInstalled v2 * [ @QjInstalled v3 * [ @KcBundle [ @KcInstalled v5 * ] ] ] ] ]")
    extra("Bridge","installedHandoff","@EfStarted v2 * [ @WdInstalled v3 * [ @WkBegan v4 * ] ] ] ]")
    jobs[++roots]="Syntax"; syntax=roots
    jobs[++roots]="Atlas"; atlas=roots
    receipts=7; unit[1]=0; unit[2]=402; unit[3]=5254; unit[4]=5688; unit[5]=6154; unit[6]=101916; unit[7]="101916Tail"
    ticket[0]="WzRaw"; ticket[402]="WzHeap"; ticket[5254]="DjMasks"; ticket[5688]="WzCall"; ticket[6154]="DjPolicy"; ticket[101916]="WzRam"; ticket["101916Tail"]="WzTail"
    for (i=1;i<=receipts;i++) jobs[++roots]="Receipt" unit[i]
    jobs[++roots]="Shore"; shore=roots
    jobs[++roots]="Jade"; jade=roots
    jobs[++roots]="Whole"; wholeJob=roots
    readLauncher()
    jobs[++roots]="Host"; hostJob=roots
    argument("Launch","launchHost","@Slab [ @LmHost v1 * [ @LhReady v2 * ] ]")
    argument("Lift","installedLift","@Slab [ @Slab [ @GePort v1 * [ @LhReady v3 * [ @LvInstalled v4 * v3 * ] ] ] ]")
    argument("Crest","lwReset","@LwReset")
    argument("Origin","lwFoundation","@LwFoundation")
    argument("Landing","lwFinish","@LwFinish")
    jobs[++roots]="World"; worldJob=roots
    argument("March","mxLaw","@MxLaw")
    argument("Mast","mxReset","@MxReset")
    argument("Muse","mxSim","@MxSim")
    jobs[++roots]="Maple"; mapleJob=roots
    argument("Node","nxDispatch","@NxDispatch")
    jobs[++roots]="Nexus"
    nexusJob=roots
    argument("Optic","oxCheck","@OxCheck")
    argument("Onset","oiInstall","@OiInstall")
    jobs[++roots]="Orbit"; orbitJob=roots
    argument("Pageant","pgInspect","@PgInspect")
    argument("Purge","pqFlush","@PqFlush")
    jobs[++roots]="Parade"; paradeJob=roots
    argument("Quiver","qvCert","@QvCert")
    argument("Query","qyBuild","@QyBuild")
    argument("Quorum","qcCut","@QcCut")
    jobs[++roots]="Quest"; questJob=roots
    argument("Yonder","yjBoth","@YjBoth")
    argument("Yam","ymLaw","@YmLaw")
    argument("Yawn","ynLaw","@YnLaw")
    argument("Yardstick","ypLaw","@YpLaw")
    argument("Yule","yuLaw","@YuLaw")
    argument("Yale","yvWeave","@YvWeave")
    jobs[++roots]="Yield"; yieldJob=roots
    argument("Zest","zcLaw","@ZcLaw")
    argument("Zinc","ziLaw","@ZiLaw")
    argument("Zenith","zeLaw","@ZeLaw")
    jobs[++roots]="Zen"
    windows=6; site[1]=402; site[2]=862; site[3]=5688; site[4]=6154; site[5]=7542; site[6]=8016
    label[402]="FlRaw"; label[862]="EwBoot"; label[5688]="FlWalk"; label[6154]="FlFill"; label[7542]="TpPages"; label[8016]="BnOk"
}
function fail(why) {
    failed=1
    print "kernel binding: " why > "/dev/stderr"
    exit 1
}
function readLauncher(   line,id,rc,end) {
    if (!launcher) fail("missing launcher inventory")
    while ((rc=(getline line < launcher))>0) {
        if (end) fail("extra launcher unit")
        if (line=="BoundWhole.form") {end=1; continue}
        if (line!~/^BoundUnit(0|[1-9][0-9]*)[.]form$/) fail("launcher unit name")
        id=substr(line,10,length(line)-14)
        if (nh ? id+0<=hid[nh]+0 : id!="0") fail("launcher unit order")
        hid[++nh]=id
    }
    close(launcher)
    if (rc<0 || !end || nh<2 || nh>=1024) fail("launcher unit count")
}
function argument(job,name,domainText) {
    jobs[++roots]=job; exportName[roots]=name; domainOf[name]=domainText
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
function imageTree(lo,hi,applied,shift,size,leaves,prefix,   mid) {
    if (lo==hi) return applied ? prefix leaves[lo] : "v" (2*size+1-lo+shift)
    mid=int((lo+hi)/2)
    return "@slabPair " imageTree(lo,mid,applied,shift,size,leaves,prefix) " * " imageTree(mid+1,hi,applied,shift,size,leaves,prefix) " *"
}
function tree(lo,hi,applied,shift) { return imageTree(lo,hi,applied,shift,n,ids,"@imBlock") }
function hostTree(applied) { return imageTree(1,nh,applied,0,nh,hid,"@HimBlock") }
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
# Both slab families have one precise dependent proof per provider. The
# conclusion names the same tree as the checked port, not a second
# independently selected program. Form has checked the complete body.
function perUnit(name,slot,whole,error,   i,u,closeT) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    for (i=1;i<=n;i++) u=u "@" slot ids[i] " v" n " * [ "
    for (i=1;i<=2*n;i++) closeT=closeT " ]"
    if (typeOf(name)!=name " T " u "@" whole " " tree(1,n,0,0) " *" closeT) fail(error)
}
# Give the window composer the identical checked code leaves, measures
# and one exact slice proof for each participating provider. Its result
# and the separately checked physical grammar target the same tree.
# The RAM and tail receipts are independent proofs about one code slab.
function blockFor(id) { return id=="101916Tail" ? 101916 : id }
function atlasProof(theorem,book,count,order,labels,   i,id,u,closeT,block) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    for (i=1;i<=n;i++) u=u domain(i,0) " [ "
    for (i=1;i<=count;i++) {
        id=order[i]; block=blockFor(id)
        if (!(block in pos)) fail("no window " id)
        u=u "@" labels[id] " v" (2*n+i-pos[block]) " * [ "
    }
    for (i=1;i<=2*n+count;i++) closeT=closeT " ]"
    if (typeOf(theorem)!=theorem " T " u "@" book " " tree(1,n,0,count) " *" closeT) fail("wrong window application")
}
# The port argument is instantiated below by the same saturated
# admittedPort spine as the two applications checked by application().
# There are n (not 2*n) outer binders here: the shift -n accounts for
# the proof binders internal to the checked port, atlas and shore terms.
function combined(    i,k,d,t,u,e,core,h,closeT,closeB,body,pk,closeP) {
    for (i=1;i<=n;i++) u=u "@Slab [ "
    u=u "@GePort " tree(1,n,0,-n) " * [ @FlBook " tree(1,n,0,1-n) " * [ "
    u=u "@WzLeaf " tree(1,n,0,2-n) " * [ @VrExtent " tree(1,n,0,3-n) " * [ "
    u=u "@JxViews " tree(1,n,0,4-n) " * [ "
    pk=6+pieces; k=5+pieces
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
    e="@Slab [ @GePort v1 * [ @FlBook v2 * [ @WzLeaf v3 * [ @VrExtent v4 * [ @JxViews v5 * [ " core "@WholeOS v" pk " *" closeP
    if (typeOf("publishedOS")!="publishedOS T " e) fail("wrong OS type")
    u=u core
    for (i=n;i>0;i--) {
        closeT=closeT " ]"
        closeB=closeB " }"
    }
    t=tree(1,n,0,k-n)
    if (typeOf("installedOS")!="installedOS T " u "@WholeOS " t " *" closeT) fail("wrong OS application type")
    body=u "@publishedOS " t " *"
    for (i=k;i>0;i--) body=body " v" i " *"
    if (substr(decl["installedOS"],index(decl["installedOS"]," : ")+3)!=body closeB) fail("wrong OS application spine")
}
function hostProof(   u,i,closeT) {
    if (found["admittedHost"]!=job) fail("missing launcher proof")
    for (i=1;i<=nh;i++) u=u "@Slab [ "
    for (i=1;i<=nh;i++) u=u "@LmSlot" hid[i] " v" nh " * [ "
    for (i=1;i<=2*nh;i++) closeT=closeT " ]"
    if (typeOf("admittedHost")!="admittedHost T " u "@LmHost " hostTree(0) " *" closeT) fail("wrong launcher application")
}
# The dependent binders count both image trees. In particular GePort,
# WholeOS and the second WorldOS index must name the very same guest.
function zenProof(   u) {
    if (found["zenOS"]!=job) fail("missing physical switch application")
    u="@Slab [ @Slab [ @YieldOS v2 * v1 * [ @ZcLaw [ @ZiLaw [ @ZeLaw [ @ZenOS v6 * v5 * ] ] ] ] ] ]"
    if (typeOf("zenOS")!="zenOS T " u) fail("wrong physical switch type")
}
function yieldProof(   u) {
    if (found["yieldOS"]!=job) fail("missing physical guard application")
    u="@Slab [ @Slab [ @GePort v1 * [ @FlBook v2 * [ @QuestOS v4 * v3 * [ "
    u=u "@YjBoth [ @YmLaw [ @YnLaw [ @YpLaw [ @YuLaw [ @YvWeave [ @YieldOS v11 * v10 * ] ] ] ] ] ] ] ] ] ] ]"
    if (typeOf("yieldOS")!="yieldOS T " u) fail("wrong physical guard type")
}
function quest(   u) {
    if (found["questOS"]!=job) fail("missing coherent cache application")
    u="@Slab [ @Slab [ @ParadeOS v2 * v1 * [ @QvCert [ @QyBuild [ @QcCut [ @QuestOS v6 * v5 * ] ] ] ] ] ]"
    if (typeOf("questOS")!="questOS T " u) fail("wrong coherent cache type")
}
function parade(   u) {
    if (found["paradeOS"]!=job) fail("missing cache application")
    u="@Slab [ @Slab [ @GePort v1 * [ @WzLeaf v2 * [ @OrbitOS v4 * v3 * [ @PgInspect [ @PqFlush [ @ParadeOS v7 * v6 * ] ] ] ] ] ] ]"
    if (typeOf("paradeOS")!="paradeOS T " u) fail("wrong cache type")
}
function orbit(   u) {
    if (found["orbitOS"]!=job) fail("missing paging application")
    u="@Slab [ @Slab [ @GePort v1 * [ @NexusOS v3 * v2 * [ @OxCheck [ @OiInstall [ @OrbitOS v6 * v5 * ] ] ] ] ] ]"
    if (typeOf("orbitOS")!="orbitOS T " u) fail("wrong paging type")
}
function nexus(   u) {
    if (found["nexusOS"]!=job) fail("missing interleaving application")
    u="@Slab [ @Slab [ @MappedOS v2 * v1 * [ @NxDispatch [ @NexusOS v4 * v3 * ] ] ] ]"
    if (typeOf("nexusOS")!="nexusOS T " u) fail("wrong interleaving type")
}
function mapped(   u) {
    if (found["mappedOS"]!=job) fail("missing mapped application")
    u="@Slab [ @Slab [ @GePort v1 * [ @WorldOS v3 * v2 * [ "
    u=u "@MxLaw [ @MxReset [ @MxSim [ @MappedOS v7 * v6 * ] ] ] ] ] ] ]"
    if (typeOf("mappedOS")!="mappedOS T " u) fail("wrong mapped type")
}
function joined(   u) {
    if (found["joinedOS"]!=job) fail("missing world application")
    u="@Slab [ @Slab [ @GePort v1 * [ @WholeOS v2 * [ @LmHost v4 * [ "
    u=u domainOf["launchHost"] " [ " domainOf["installedLift"] " [ @KrBundle [ @KcBundle [ "
    u=u "@LwReset [ @LwFoundation [ @LwFinish [ @WorldOS v12 * v11 * ] ] ] ] ] ] ] ] ] ] ] ]"
    if (typeOf("joinedOS")!="joinedOS T " u) fail("wrong world type")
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
        perUnit("admittedSyntax","VrSlot","VrExtent","wrong decoder application")
    } else if (job==jade) {
        if (found["admittedJade"]!=job) fail("missing caller proof")
        perUnit("admittedJade","JxSlot","JxViews","wrong caller application")
    } else if (job==atlas) {
        if (found["admittedWindows"]!=job) fail("missing windows")
        atlasProof("admittedWindows","FlBook",windows,site,label)
    } else if (job==shore) {
        if (found["admittedDock"]!=job) fail("missing dock")
        atlasProof("admittedDock","WzLeaf",receipts,unit,ticket)
    } else if (job>atlas && job<shore) {
        id=unit[job-atlas]; w="djPort" id
        if (found["imBlock" blockFor(id)]!=job || found[w]!=job) fail("missing receipt " id)
        if (typeOf(w)!=w " T @" ticket[id] " @imBlock" blockFor(id) " *") fail("wrong receipt " id)
    } else if (job<wholeJob) {
        if (found[exportName[job]]!=job) fail("missing " exportName[job])
    } else if (job==wholeJob) {
        if (found["installedOS"]!=job || found["publishedOS"]!=job) fail("missing OS application")
        combined()
    } else if (job==hostJob) {
        hostProof()
    } else if (job==worldJob) {
        joined()
    } else if (job==mapleJob) {
        mapped()
    } else if (job==nexusJob) {
        nexus()
    } else if (job==orbitJob) {
        orbit()
    } else if (job==paradeJob) {
        parade()
    } else if (job==questJob) {
        quest()
    } else if (job==yieldJob) {
        yieldProof()
    } else if (job<roots) {
        w=exportName[job]
        if (found[w]!=job || typeOf(w)!=w " T " domainOf[w]) fail("wrong launcher argument " w)
    } else if (job==roots) {
        zenProof()
    } else if (job>roots+2*n) {
        id=hid[job-roots-2*n]; w="lmUnit" id
        if (found["HimBlock" id]!=job || found[w]!=job) fail("missing launcher provider " id)
        if (typeOf("HimBlock" id)!="HimBlock" id " D @Slab") fail("not a launcher slab " id)
        if (typeOf(w)!=w " T @LmSlot" id " @HimBlock" id " *") fail("wrong launcher provider " id)
    } else if (job>roots+n) {
        i=job-roots-n; id=ids[i]; w="jmUnit" id
        if (found["imBlock" id]!=job || found[w]!=job) fail("missing caller provider " id)
        if (typeOf(w)!=w " T @JxSlot" id " @imBlock" id " *") fail("wrong caller provider " id)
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
    if (!last || n<2 || n>=1024 || ++job>2*n+nh+roots) fail("unit count")
    wanted=(job<=roots ? jobs[job] : job<=roots+n ? "Provider" ids[job-roots] :
            job<=roots+2*n ? "Jewel" ids[job-roots-n] : "Fuse" hid[job-roots-2*n])
    if (FILENAME!=ARGV[job+1]) fail("empty job before " wanted)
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
    if (job!=2*n+nh+roots) fail("incomplete kernel")
    if (ARGC!=job+2) fail("empty trailing job")
    # Fully saturated closed applications. All share the very same
    # concrete subjects, proof arguments and admittedPort term.
    for (j=3;j<=apps;j++) {
        printf "@%s",names[j]
        for (i=1;i<=n;i++) printf " %s *",value[i]
        for (i=1;i<=n;i++) printf " %s *",proof[i]
        print " : @" goal[j] " " tree(1,n,1) " *"
    }
    printf "@zenOS %s * %s * ",hostTree(1),tree(1,n,1)
    printf "@yieldOS %s * %s * @admittedPort",hostTree(1),tree(1,n,1)
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @admittedWindows"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    for (i=1;i<=windows;i++) printf " @ewPort%s *",site[i]
    printf " * @questOS %s * %s * ",hostTree(1),tree(1,n,1)
    printf "@paradeOS %s * %s * @admittedPort",hostTree(1),tree(1,n,1)
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @admittedDock"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    for (i=1;i<=receipts;i++) printf " @djPort%s *",unit[i]
    printf " * "
    printf "@orbitOS %s * %s * @admittedPort",hostTree(1),tree(1,n,1)
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @nexusOS %s * %s * ",hostTree(1),tree(1,n,1)
    printf "@mappedOS %s * %s * @admittedPort",hostTree(1),tree(1,n,1)
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @joinedOS %s * %s * @admittedPort",hostTree(1),tree(1,n,1)
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @installedOS"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    printf " @admittedPort"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " %s *",proof[i]
    printf " * @admittedWindows"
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
    printf " * @admittedJade"
    for (i=1;i<=n;i++) printf " %s *",value[i]
    for (i=1;i<=n;i++) printf " @jmUnit%s *",ids[i]
    printf " *"
    for (i=1;i<=pieces;i++) printf " @%s *",parts[i]
    printf " * @admittedHost"
    for (i=1;i<=nh;i++) printf " @HimBlock%s *",hid[i]
    for (i=1;i<=nh;i++) printf " @lmUnit%s *",hid[i]
    printf " * @launchHost * @installedLift * @krBundle * @kcBundle * @lwReset * @lwFoundation * @lwFinish *"
    printf " * @mxLaw * @mxReset * @mxSim *"
    print " * @nxDispatch * * @oxCheck * @oiInstall * * @pgInspect * @pqFlush * * @qvCert * @qyBuild * @qcCut * * @yjBoth * @ymLaw * @ynLaw * @ypLaw * @yuLaw * @yvWeave * * @zcLaw * @ziLaw * @zeLaw * : @ZenOS " hostTree(1) " * " tree(1,n,1) " *"
}
