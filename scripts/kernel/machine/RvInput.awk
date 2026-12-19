# Propose a proof for the exact serialized program and physical RV64
# payload, not for a second invocation of the emitter. Each computed
# address and opcode witness is checked by Form against literal bytes.
function reject(why) {
    bad = 1
    print "RV input: " why > "/dev/stderr"
    exit 1
}
function rvLegal(n) {
    if (n < 5 || n > 31) reject("reserved register")
    return (n < 16 ? "rvOrd" : "RVOrdinary_x") n
}
function within(i) {
    return "(OWithin_fits " le(i) " " le(rows-i) " certN " low(i) " " low(rows-i) " " plus(i,rows-i) ")"
}
# Width as a sequence of four-byte increments, not a claimed size.
function span(p,end,    w,z) {
    z = p - origin
    w = "(rvUnit " le(z) " " le(z+4) args(E,p,4) " " low(z) " " plus(z,4) ")"
    if (p+4 == end) return w
    return "(rvMerge " le(z) " " le(z+4) " " le(end-origin) " " tape(E,p,4) " " rvBytes(p+4,end-p-4) " " w " " span(p+4,end) ")"
}
function address(i) { return "(certLab " le(i) ")" }
function witness(i) { return "pointer" i }
function point(i,path,    a) {
    if (seen[i]==path) return
    seen[i] = path
    a = le(pos[i]-origin)
    print "theorem " witness(i) " : RVOffset " address(i) " " a " := rvHere " a > path
}
function route(i,    t,neg,d,pc,to,limit,delta,raw,how,move,cert) {
    t = tgt[i]
    neg = t < i
    d = neg ? i-t : t-i
    pc = pos[i]-origin
    to = pos[t]-origin
    limit = op[i] == 6 ? 4096 : 1048576
    if (to-pc < -limit || to-pc >= limit) reject("jump out of range")
    delta = to-pc + (neg ? 4294967296 : 0)
    how = neg ? "back" : "forward"
    move = plus(neg ? t : i, d)
    cert = "(rv_" how " certLab certN " le(i) " " le(d) " " le(t) oqDigits(delta,4) " " low(i) " " low(d) " " within(t) " " move
    cert = cert " " le(pc) " " le(to) " " witness(i) " " witness(t) " " low(pc) " " low(to) " " plus(pc,delta) ")"
    raw = " " oct(neg) " " le(d) " " le(to)
    if (op[i] == 6) raw = raw oqDigits(delta%65536,2) " " rvLegal(a[i]+5)
    else raw = raw oqDigits(delta%16777216,3)
    return raw " " cert
}
function rvFields(i,    k,x,y,z,u,v,w,at,s,plan) {
    k = op[i]
    x = a[i]; y = b[i]; z = c[i]
    u = oct(x+5)
    at = " certLab certN " le(i) " "
    if (k == 0) {
        v = tape(S,32*i+16,8)
        s = "literal" at oct(x) args(S,32*i+16,8) " code" i " " digit[i]
        plan = "rvPlain (rvPlanLiteral " u " " v ")"
    } else if (k <= 2) {
        v = oct(y+5); w = oct(z+5)
        s = (k==1 ? "add" : "sub") at oct(x) " " oct(y) " " oct(z) " " rvLegal(x+5) " " rvLegal(y+5) " " rvLegal(z+5)
        plan = "rvPlain (rvPlan" (k==1 ? "Add" : "Sub") " " u " " v " " w ")"
    } else if (k <= 4) {
        s = (k==3 ? "load" : "store") at oct(x) " " oct(y) " " rvLegal(x+5) " " rvLegal(y+5)
        plan = "rvPlain (rvPlan" (k==3 ? "Ld" : "Sd") " " u " " oct(y+5) ")"
    } else if (k == 5) {
        s = "fence" at
        plan = "rvPlain rvPlanFence"
    } else {
        s = (k==6 ? "branch" at oct(x) : "jump" at) route(i)
        plan = (k==6 ? "rvIfZero " u : "rvGoTo") " " le(pos[tgt[i]]-origin)
    }
    rvAction = plan
    return "(RVRecord_" s ")"
}
function rvAdvance(i) {
    if (op[i] == 0) {
        pc = rvDigits(pc,stop,a[i]+5,"value" i)
        digit[i] = digitProof
        digits[i] = digitTerms
    } else pc += (op[i]==2 ? 16 : (op[i]==3 || op[i]==4 ? 12 : 4))
}
# Keep each subtree shared. Expanding the entire lookup table at every
# use of the same PC overwhelms the converter on real seed programs.
function rvPage(n,k,scale,    a,b,p,name) {
    if (k < 5) p = page(n,k,scale,origin)
    else {
        a = rvPage(n,k-1,scale)
        if (n+2^k > rows) return a
        b = rvPage(n+2^k,k-1,scale)
        p = "oSplit" k " " a " " b
    }
    if (k < 7) return "(" p ")"
    if (!(p in subtree)) {
        name = "labelNode" (++nodes)
        subtree[p] = name
        print "def " name " : OPage := " p > layout
    }
    return subtree[p]
}
function rvBytes(p,n) {
    if (n <= 64) return tape(E,p,n)
    return "(xJoin " tape(E,p,64) " " rvBytes(p+64,n-64) ")"
}
