# Additional fail-closed policy for a pinned Form architecture, not a
# substitute parser or proof checker. Run in the snapshotted source tree.
# In particular an actor cannot choose a more permissive interpretation
# of its own plan. Form checks the corresponding proposition by term.
function reject(why) {
    print "FIP admission: " FILENAME ":" FNR ": " why > "/dev/stderr"
    failed = 1
    exit 1
}
function gate(caller, name) {
    if (caller ~ /^map/) return 0
    if (name == "fipReject") return caller == "runClient"
    if (name == "fipInput") return caller == "runSource" || caller == "runClient"
    # A service can only return an accepted request. No unsolicited messages.
    if (caller == "runReply" && name == "fipNew") return 0
    if (name == "fipOutput")
        return caller == "runSink" || owner[caller] == "AppMisuse"
    if (name == "fipMap") return caller == "runMapper"
    return name ~ /^fip(Self|Held|Sender|Send|Take|Post|Recv|Drop|New|Get|Set|Peek|Poke|Length|Trim)$/
}
# Form x86 procedures have <= 120 eight-byte slots, aligned to 16 bytes,
# plus the saved base pointer and return address. The two raw I/O leaves
# fit the same conservative bound. Never re-enter the stack pivot.
function depth(p,    i,d,maxDepth) {
    if (p == "fpOnStack" || visiting[p] || !(p in owner)) reject("unsafe call graph: " p)
    if (height[p]) return height[p]
    visiting[p] = 1
    for (i = 1; i <= edges[p]; i++) {
        d = depth(child[p,i])
        if (d > maxDepth) maxDepth = d
    }
    visiting[p] = 0
    return height[p] = 1 + maxDepth
}
BEGIN {
    policy = " Vote Vote literal finish both both"
    for (i = 1; i <= 9; i++) policy = policy " scalar"
    for (i = 1; i <= 6; i++) policy = policy " deny"
    for (i = 1; i <= 4; i++) policy = policy " forbid"
}
FILENAME == "FipProfile.form" {
    if (footer) reject("trailing contract data")
    if ($1 == "contract") {
        if (!length(contract) || $0 != "contract " contract) reject("unexpected architecture contract")
        footer = 1
        next
    }
    if (FNR == 1 && $0 == "architecture 2") next
    if ($1 == "module") {
        if (mod == "AppStage" || $2 !~ /^[A-Za-z][A-Za-z0-9]*$/ || modules[$2]++ ||
            $3 !~ /^[0-9a-f]+$/ || length($3) != 64 || $0 != "module " $2 " " $3)
            reject("invalid module inventory")
        mod = $2
        app = (mod ~ /^App/)
        next
    }
    if ($1 == "trust") {
        if (mod != "FpEntry" || $2 !~ /^fp(RawRead|RawWrite|OnStack)$/) reject("unexpected trust")
        owner[$2] = mod
        next
    }
    if ($1 == "proc") {
        p = $2
        if (p in owner) reject("duplicate proc")
        owner[p] = mod
        arity[p] = $3
        for (i = 5; i <= NF; i++) child[p,++edges[p]] = $i
        if (!app) next
        if (mod ~ /^App(Stage|Tool|Reply|Keys)$/ && p != "run" substr(mod,4))
            reject("unexpected package procedure")
        if ($3 != 1 || $4 !~ /^-----\//) reject("actor has direct effects or non-scalar interface")
        actor[p] = 1
        check = "law confined_" p " : Admitted (Plan_" p policy
        for (i = 5; i <= NF; i++) {
            if (!gate(p, $i) || !($i in arity) || arity[$i] !~ /^[0-3]$/)
                reject("forbidden callee " $i " in " p)
            check = check " gate" arity[$i]
        }
        obligation[check " no)"] = p
        next
    }
    if ($1 == "flow") {
        if (app && (owner[$2] != mod || $0 != "flow " $2 " Plan_" $2 || flow[$2]++))
            reject("unexpected actor flow")
        next
    }
    if ($1 == "law") {
        if ($0 in obligation) {
            if (owner[obligation[$0]] != mod || proof[obligation[$0]]++) reject("misplaced certificate")
        } else if ($2 ~ /^confined_/ || (mod == "AppStage" && $0 != "law StageDataChecked : StageData"))
            reject("wrong confinement obligation")
        next
    }
    if (app || $1 != "cut") reject("unexpected directive or actor loop")
    next
}
FNR == 1 {
    if (inside) reject("unterminated actor")
    mod = FILENAME
    sub(/\.form$/, "", mod)
    app = (mod ~ /^App/)
}
FILENAME ~ /^(Stage|Tool|Reply|Keys)Proof[.]form$/ {
    if (FNR == 1) {
        slot = mod
        sub(/Proof$/, "", slot)
        if ($0 != "import FpAdmission" || custom["App" slot]++)
            reject(tolower(slot) " proof must import only FpAdmission")
        next
    }
    if (/^($|#)/) next
    if (/^ +(import|system|machine|space|string|proc|layout|def|theorem|axiom|trust)( |$)/)
        reject("indented declaration in package proof")
    if (/^ / || $0 ~ ("^(def|theorem) (Plan_run" slot "|confined_run" slot "|" slot "[A-Za-z0-9_]*) ")) next
    reject(tolower(slot) " proof must only extend FpAdmission with local terms")
}
$1 == "machine" && mod != "FpEntry" { reject("raw instructions outside veneer") }
!app || !NF || $1 ~ /^#/ { next }
!inside {
    proofRoot = mod (mod == "AppPing" || mod == "AppMisuse" ? "Flow" : "Law")
    if (custom[mod]) proofRoot = substr(mod, 4) "Proof"
    if ($0 == "import " proofRoot) next
    if ($0 == "system implements FipProfile") next
    p = $2
    if ($1 != "proc" || NF != 3 || owner[p] != mod || !actor[p] || body[p]++)
        reject("unexpected actor declaration")
    inside = 1
    lines = 0
    next
}
$0 == "end" { inside = 0; next }
{
    if (++lines > 128) reject("oversize actor turn")
    if ($1 == "local" || $1 == "return") next
    if (NF == 1 && $1 ~ /^[A-Za-z][A-Za-z0-9_]*:$/) { label[p,$1] = 1; next }
    if (($1 == "goto" && NF == 2) || ($1 == "if" && $5 == "goto" && NF == 6)) {
        if ((p,$NF ":") in label) reject("backward branch")
        next
    }
    if ($1 == "call" || ($2 == "=" && $3 == "call")) {
        if (!gate(p, $1 == "call" ? $2 : $4)) reject("forbidden actor call")
        next
    }
    if ($2 == "=" && (NF == 3 || (NF == 5 && $4 ~ /^(\+|-|\*|<<|>>|&|\||\^)$/))) next
    reject("non-scalar actor statement")
}
END {
    if (failed) exit 1
    if (length(contract) && !footer) reject("missing architecture contract")
    if (inside || (modules["AppStage"] && (!custom["AppStage"] || !actor["runStage"]))) reject("missing stage")
    for (p in actor) {
        if (!proof[p] || !flow[p] || !body[p]) reject("missing confinement proof or body for " p)
        count++
    }
    bound = 16 + 976 * depth("fpDispatch")
    if (!count || bound > 16384) reject("invalid actor or stack bound")
    print "FIP: " count " actor entries, private stack envelope " bound " / 16384 bytes"
}
