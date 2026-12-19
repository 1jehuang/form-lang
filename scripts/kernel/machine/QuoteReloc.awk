# Second subject for every relocation. Read the absolute destination
# directly from the source label / procedure / global binding. The proof
# of its equality to the encoded operand uses the exact same GValid leaf.
function fixup(first,last,iv,ov,mask,op,target,slot,    size,base,delta,pc,dst,body,proof,advance,disp,view) {
    size=slot!="" ? 7 : last-first
    base=first+size
    if (first<0 || base>=16777216 || size<1 || size>80 || target<0) reject("relocation extent")
    delta=le32(target-base)
    pc="(x8 " le32(first) " b00 b00 b00 b00)"
    dst="(x8 " le32(target) " b00 b00 b00 b00)"
    body=tape(first,size)
    view=site(first,last-first) " " iv " " ov
    advance="(raAdvance " substr(le32(first),1,11) " " byte8(size) " " body " raCount" size ")"
    disp="(raTarget " pc " " body " " substr(le32(base),1,11) " " delta " " advance ")"
    if (slot!="")
        proof="raGlobal " pc " " delta " " tape(base,last-base) " " slot " " dst
    else proof="raControl " view " " mask " " op " (xS32 " delta ") " dst
    proof=proof " Bound0 " disp
    view=view " (raAbsolute " op " " dst ") " mask
    if (proof !~ /^[ A-Za-z0-9_()]+$/ || view !~ /^[ A-Za-z0-9_()]+$/) reject("relocation syntax")
    print unitNo " Bound" bound "\t" view "\t" proof >> changes
}
