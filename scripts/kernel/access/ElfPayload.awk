# od -An -v -tx1 -N 512088 form-kernel.elf | awk -f ElfPayload.awk > ElfPayload.form
# 0x7d058 is the exclusive end of the last file-backed LOAD.
# Reference ELF32 little-endian words, including the frozen section metadata.
function words(s,   i,j,n,w) {
    n = split(s,w," ")
    for (i=1;i<=n;i++) for (j=7;j>0;j-=2) ref[k++] = substr(w[i],j,2)
}
BEGIN {
    pos=k=0
    words("464c457f 00010101 00000000 00000000 00030002 00000001 0010000c 00000034")
    words("0008c914 00000000 00200034 00280007 00080009")
    # type, offset, virtual, physical, filesz, memsz, flags, align
    words("00000001 00000000 000ff000 000ff000 00000114 00000114 00000004 00001000")
    words("00000001 00001000 00100000 00100000 0007974a 0007974a 00000005 00001000")
    words("00000001 0007b000 0017a000 0017a000 00001330 00001330 00000004 00001000")
    words("00000001 0007d000 0017c000 0017c000 00000058 001b7030 00000006 00001000")
    words("00000004 0007c308 0017b308 0017b308 00000028 00000028 00000004 00000008")
    words("6474e553 0007c308 0017b308 0017b308 00000028 00000028 00000004 00000008")
    words("6474e551 00000000 00000000 00000000 00000000 00000000 00000006 00000004")
    k=4096
    words("1badb002 00000003 e4524ffb")
}
function fail() { bad=1; print "invalid ELF byte stream at offset " pos > "/dev/stderr"; exit 1 }
{
    if (!NF) fail()
    for (i=1;i<=NF;i++) {
        if (pos>=512088 || $i !~ /^[[:xdigit:]][[:xdigit:]]$/) fail()
        if (pos<276 || (pos>=4096 && pos<4108) || (pos>=503808 && pos<508720) || pos>=512000)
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
    if (pos!=512088) fail()
    print "import SystemEncoding\nimport AccessLiteral\n"
    # Reuse partial applications, not a unary expansion at every byte.
    for (i=0;i<256;i++) printf "def eh%02x : NList -> NList := cons ib%02x\n",i,i
    payload("geH",0,276)
    payload("geB",4096,12)
    bytes("gepHeader",ref,0,276)
    bytes("gepBoot",ref,4096,12)
    print "theorem geHeaders : Eq NList geH gepHeader := refl NList geH"
    print "theorem geMagic : Eq NList geB gepBoot := refl NList geB"
    payload("geD",512000,88)
    payload("geR",503808,4912)
}
