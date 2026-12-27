# od -An -v -tx1 -N 528472 form-kernel.elf | awk -f ElfPayload.awk > ElfPayload.form
# 0x81058 is the exclusive end of the last file-backed LOAD.
# Reference ELF32 little-endian words, including the frozen section metadata.
function words(s,   i,j,n,w) {
    n = split(s,w," ")
    for (i=1;i<=n;i++) for (j=7;j>0;j-=2) ref[k++] = substr(w[i],j,2)
}
BEGIN {
    pos=k=0
    words("464c457f 00010101 00000000 00000000 00030002 00000001 0010000c 00000034")
    words("000912c4 00000000 00200034 00280007 00080009")
    # type, offset, virtual, physical, filesz, memsz, flags, align
    words("00000001 00000000 000ff000 000ff000 00000114 00000114 00000004 00001000")
    words("00000001 00001000 00100000 00100000 0007d8e4 0007d8e4 00000005 00001000")
    words("00000001 0007f000 0017e000 0017e000 00001400 00001400 00000004 00001000")
    words("00000001 00081000 00180000 00180000 00000058 0023a030 00000006 00001000")
    words("00000004 000803d8 0017f3d8 0017f3d8 00000028 00000028 00000004 00000008")
    words("6474e553 000803d8 0017f3d8 0017f3d8 00000028 00000028 00000004 00000008")
    words("6474e551 00000000 00000000 00000000 00000000 00000000 00000006 00000004")
    k=4096
    words("1badb002 00000003 e4524ffb")
}
function fail() { bad=1; print "invalid ELF byte stream at offset " pos > "/dev/stderr"; exit 1 }
{
    if (!NF) fail()
    for (i=1;i<=NF;i++) {
        if (pos>=528472 || $i !~ /^[[:xdigit:]][[:xdigit:]]$/) fail()
        if (pos<276 || (pos>=4096 && pos<4108) || (pos>=520192 && pos<525312) || pos>=528384)
            raw[pos]=tolower($i)
        pos++
    }
}
# Name tails so the parser never needs to nest thousands of applications.
function bytes(name,a,start,len,   end,lo,i,tail,id) {
    tail="nil"
    for (end=start+len; end>start; end=lo) {
        lo=end-64
        if (lo<start) lo=start
        id=(lo==start ? name : "gep" name lo)
        printf "def %s : NList := ",id
        for (i=lo;i<end;i++) printf "eh%s (",a[i]
        printf "%s",tail
        for (i=lo;i<end;i++) printf ")"
        print ""
        tail=id
    }
}
function payload(name,start,len) {
    bytes(name,raw,start,len)
    printf "theorem %sSize : Eq Nat (siLength %s) (alLit 0x%x) := refl Nat (siLength %s)\n",name,name,len,name
}
END {
    if (bad) exit 1
    if (pos!=528472) fail()
    print "import SystemEncoding\nimport AccessLiteral\n"
    # Reuse partial applications, not a unary expansion at every byte.
    for (i=0;i<256;i++) printf "def eh%02x : NList -> NList := cons ib%02x\n",i,i
    payload("geH",0,276)
    payload("geB",4096,12)
    bytes("gepHeader",ref,0,276)
    bytes("gepBoot",ref,4096,12)
    print "theorem geHeaders : Eq NList geH gepHeader := refl NList geH"
    print "theorem geMagic : Eq NList geB gepBoot := refl NList geB"
    payload("geD",528384,88)
    payload("geR",520192,5120)
}
