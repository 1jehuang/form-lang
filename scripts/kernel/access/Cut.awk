# The full imports exceed the module and term arenas. Copy the entire
# declaration closure (not interfaces or opaque assumptions). The native
# checker checks every retained body, and the binder checks agreement
# between jobs, including the independently checked image and port. Work in a fresh dir.
function fail(why) {
    print "kernel application: " why > "/dev/stderr"
    exit 1
}
function visit(mod,    f,line,rc,name,saw,word) {
    if (status[mod]==2) return
    if (status[mod]) fail("cyclic import " mod)
    f=mod ".form"
    status[mod]=1
    while ((rc=(getline line < f))>0) {
        if (line ~ /^import [A-Za-z][A-Za-z0-9_]*$/) {
            if (name) fail("late import in " mod)
            visit(substr(line,8))
            continue
        }
        if (line ~ /^(theorem|def) [A-Za-z][A-Za-z0-9_]*([ \t]|$)/) {
            split(line,word," ")
            name=word[2]
            if (name!~/^[A-Za-z][A-Za-z0-9_]*$/ || name in body) fail("invalid or duplicate name " name)
            order[++count]=name
        } else if (line!~/^($|[ #\t])/) fail("unexpected line in " mod)
        if (name) {
            if (line ~ /%(type|ctor|rec)/) need[name]=1
            body[name]=body[name] line "\n"
        } else if (line !~ /^[ \t]*(#|$)/) fail("missing owner in " mod)
    }
    close(f)
    if (rc<0) fail("unreadable " f)
    status[mod]=2
}
BEGIN {
    if (root=="fuse") {
        if (id!~/^(0|[1-9][0-9]*)$/) fail("launcher unit name")
        visit("HostProof" id)
        slice="Fuse" id "Slice"
        need["lmUnit" id]=1
    } else if (root=="host") {
        visit("HostLink")
        slice="HostSlice"
        need["admittedHost"]=1
    } else if (root=="launch") {
        visit("LaunchFlight")
        slice="LaunchSlice"
        need["launchHost"]=1
    } else if (root=="lift") {
        visit("InstalledLift")
        slice="LiftSlice"
        need["installedLift"]=1
    } else if (root=="crest") {
        visit("LandingReset")
        slice="CrestSlice"
        need["lwReset"]=1
    } else if (root=="origin") {
        visit("LandingFoundation")
        slice="OriginSlice"
        need["lwFoundation"]=1
    } else if (root=="landing") {
        visit("LandingFinish")
        slice="LandingSlice"
        need["lwFinish"]=1
    } else if (root=="march") {
        visit("MapleCore")
        slice="MarchSlice"
        need["mxLaw"]=1
    } else if (root=="mast") {
        visit("MapleReset")
        slice="MastSlice"
        need["mxReset"]=1
    } else if (root=="muse") {
        visit("MapleCore")
        slice="MuseSlice"
        need["mxSim"]=1
    } else if (root=="maple") {
        visit("MapleWorld")
        slice="MapleSlice"
        need["mappedOS"]=1
    } else if (root=="node") {
        visit("NauticDispatch")
        slice="NodeSlice"
        need["nxDispatch"]=1
    } else if (root=="nexus") {
        visit("NexusWorld")
        slice="NexusSlice"
        need["nexusOS"]=1
    } else if (root=="optic") {
        visit("OvenCheck")
        slice="OpticSlice"
        need["oxCheck"]=1
    } else if (root=="onset") {
        visit("OilInstall")
        slice="OnsetSlice"
        need["oiInstall"]=1
    } else if (root=="orbit") {
        visit("OvenWorld")
        slice="OrbitSlice"
        need["orbitOS"]=1
    } else if (root=="pageant") {
        visit("PageantProof")
        slice="PageantSlice"
        need["pgInspect"]=1
    } else if (root=="purge") {
        visit("ParadeFlush")
        slice="PurgeSlice"
        need["pqFlush"]=1
    } else if (root=="parade") {
        visit("ParadeWorld")
        slice="ParadeSlice"
        need["paradeOS"]=1
    } else if (root=="quiver") {
        visit("QuiverCert")
        slice="QuiverSlice"
        need["qvCert"]=1
    } else if (root=="query") {
        visit("QueryProof")
        slice="QuerySlice"
        need["qyBuild"]=1
    } else if (root=="quorum") {
        visit("QuorumProof")
        slice="QuorumSlice"
        need["qcCut"]=1
    } else if (root=="quest") {
        visit("QuestWorld")
        slice="QuestSlice"
        need["questOS"]=1
    } else if (root=="yonder") {
        visit("YonderProof")
        slice="YonderSlice"
        need["yjBoth"]=1
    } else if (root=="yam") {
        visit("YamCert")
        slice="YamSlice"
        need["ymLaw"]=1
    } else if (root=="yawn") {
        visit("YawnProof")
        slice="YawnSlice"
        need["ynLaw"]=1
    } else if (root=="yardstick") {
        visit("YardstickCert")
        slice="YardstickSlice"
        need["ypLaw"]=1
    } else if (root=="yule") {
        visit("YuleProof")
        slice="YuleSlice"
        need["yuLaw"]=1
    } else if (root=="yale") {
        visit("YaleProof")
        slice="YaleSlice"
        need["yvWeave"]=1
    } else if (root=="yield") {
        visit("YieldWorld")
        slice="YieldSlice"
        need["yieldOS"]=1
    } else if (root=="zest") {
        visit("ZestProof")
        slice="ZestSlice"
        need["zcLaw"]=1
    } else if (root=="zinc") {
        visit("ZincProof")
        slice="ZincSlice"
        need["ziLaw"]=1
    } else if (root=="zenith") {
        visit("ZenithProof")
        slice="ZenithSlice"
        need["zeLaw"]=1
    } else if (root=="zen") {
        visit("ZenWorld")
        slice="ZenSlice"
        need["zenOS"]=1
    } else if (root=="world") {
        visit("LandingWorld")
        slice="WorldSlice"
        need["joinedOS"]=1
    } else if (root=="loans") {
        visit("LoanImage")
        slice="LoansSlice"
        need["admittedLoans"]=1
        c=split(required,want," ")
        if (!c) fail("no loan requirements")
        for (j=1;j<=c;j++) need[want[j]]=1
    } else if (root=="physical") {
        visit("InstalledPure")
        slice="BareSlice"
        c=split(required,want," ")
        if (!c) fail("no requirements")
        for (j=1;j<=c;j++) need[want[j]]=1
    } else if (root=="jewel") {
        if (id!~/^(0|[1-9][0-9]*)$/) fail("caller unit name")
        visit("JadeProof" id)
        slice="Jewel" id "Page"
        need["jmUnit" id]=1
    } else if (root=="jade") {
        visit("ApplyJade")
        slice="JadeSlicePart"
        need["admittedJade"]=1
    } else if (root=="syntax") {
        visit("ApplySyntax")
        slice="SyntaxSlice"
        need["admittedSyntax"]=1
    } else if (root=="atlas" || root=="bytes" || root=="chart" || root=="trail" || root=="fleet" || root=="flight" ||
               root=="crate" || root=="dock" || root=="draw" || root=="wash" || root=="spring" || root=="bend" || root=="brook" || root=="bay" || root=="wave" || root=="hoist" || root=="quartz" || root=="jet" || root=="routes" || root=="kite" || root=="jetway" || root=="kestrel" || root=="keep" || root=="receipt" || root=="shore") {
        if (root=="atlas") {
            visit("InstalledWindows")
            slice="AtlasSlice"
        } else if (root=="chart") {
            visit("InstalledChart")
            slice="ChartSlice"
        } else if (root=="fleet") {
            visit("InstalledFleet")
            slice="FleetSlice"
        } else if (root=="flight") {
            visit("InstalledFlight")
            slice="FlightSlice"
        } else if (root=="receipt") {
            if (id!~/^(0|402|5254|5688|6154|102125|102125Tail)$/) fail("ticket name")
            visit("Ticket" id)
            slice="Receipt" id "Slab"
        } else if (root=="crate") {
            visit("InstalledCrate")
            slice="CrateSlice"
        } else if (root=="dock") {
            visit("InstalledDock")
            slice="DockSlice"
        } else if (root=="draw") {
            visit("InstalledDraw")
            slice="DrawSlice"
        } else if (root=="wash") {
            visit("InstalledWash")
            slice="WashSlice"
        } else if (root=="spring") {
            visit("InstalledSpring")
            slice="SpringSlice"
        } else if (root=="routes") {
            visit("JavelinSet")
            slice="RoutesSlice"
        } else if (root=="kite") {
            visit("KiteBundle")
            slice="KiteSlice"
        } else if (root=="jetway") {
            visit("InstalledJetway")
            slice="JetwaySlice"
        } else if (root=="kestrel") {
            visit("KestrelBundle")
            slice="KestrelSlice"
        } else if (root=="keep") {
            visit("InstalledKeep")
            slice="KeepSlice"
        } else if (root=="jet") {
            visit("InstalledJet")
            slice="JetSlice"
        } else if (root=="quartz") {
            visit("InstalledQuartz")
            slice="QuartzSlice"
        } else if (root=="hoist") {
            visit("InstalledHoist")
            slice="HoistSlice"
        } else if (root=="bend") {
            visit("InstalledBend")
            slice="BendSlice"
        } else if (root=="brook") {
            visit("InstalledBrook")
            slice="BrookSlice"
        } else if (root=="bay") {
            visit("InstalledBay")
            slice="BaySlice"
        } else if (root=="wave") {
            visit("InstalledWave")
            slice="WaveSlice"
        } else if (root=="shore") {
            visit("InstalledShore")
            slice="ShoreSlice"
        } else if (root=="trail") {
            visit("InstalledTrail")
            slice="TrailSlice"
        } else {
            visit("InstalledBytes")
            slice="BytesSlice"
        }
        c=split(required,want," ")
        if (!c) fail("missing window requirements")
        for (j=1;j<=c;j++) need[want[j]]=1
    } else if (root=="provider") {
        if (id!~/^(0|[1-9][0-9]*)$/) fail("provider name")
        visit("Evidence" id)
        slice="Evidence" id "Part"
        c=split(required,want," ")
        if (!c) fail("no requirements")
        for (j=1;j<=c;j++) need[want[j]]=1
    } else if (root=="reset") {
        visit("ApplyReset")
        slice="TableSlice"
        need["installedTables"]=need["rxExecutable"]=1
        need["rzEdge20"]=need["rzEdge22"]=need["rzEdge24"]=need["rzEdge26"]=1
        need["rzEdge32"]=need["rzEdge40"]=need["rzEdge84"]=1
    } else if (root=="kernel" || root=="start" || root=="dispatch" || root=="range" || root=="bridge" || root=="whole") {
        if (root=="kernel") {
            visit("InstalledKernel")
            slice="BodySlice"
        } else if (root=="start") {
            visit("InstalledEntry")
            slice="StartSlice"
        } else if (root=="dispatch") {
            visit("InstalledDispatch")
            slice="DispatchSlice"
        } else if (root=="bridge") {
            visit("InstalledHandoff")
            slice="BridgeSlice"
        } else if (root=="range") {
            visit("InstalledLimit")
            slice="LimitSlice"
        } else {
            visit("ApplyOS")
            slice="WholeSlice"
        }
        c=split(required,want," ")
        if (!c) fail("no kernel requirements")
        for (j=1;j<=c;j++) need[want[j]]=1
    } else if (!root) {
        visit("Apply")
        slice="KernelSlice"
        need["installedImage"]=1
    } else fail("unknown root")
    if (!root || root=="kernel" || root=="start" || root=="reset") need["geHeaders"]=need["geMagic"]=1
    # Globals only refer to earlier globals. Exact-token selection may
    # over-retain a name also used as a binder, but never drops a proof.
    for (i=count;i>0;i--) {
        name=order[i]
        if (name in need) {
            text=body[name]
            gsub(/#[^\n]*/,"",text)
            n=split(text,ids,/[^A-Za-z0-9_]+/)
            for (j=1;j<=n;j++) if (ids[j] in body) need[ids[j]]=1
        }
    }
    for (name in need) if (!(name in body)) fail("missing " name)
    for (i=1;i<=count;i++) {
        name=order[i]
        if (!(name in need)) continue
        if (!file || size+length(body[name])>52000) {
            if (file) close(file)
            mod=slice (++page)
            file=mod ".form"
            print "import " mod
            size=0
        }
        printf "%s",body[name] > file
        size+=length(body[name])
    }
    close(file)
}
