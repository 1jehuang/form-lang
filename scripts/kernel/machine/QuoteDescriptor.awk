# Called after entryProof for the ELF32 kernel only.
function descriptorField(pos,n,expected,    i,actual) {
    actual="(x" n
    for (i=0;i<n;i++) actual=actual " b" elfByte[pos+i]
    emit("EntryMatch " expected " " actual ") := entrySame " expected)
}
function descriptorAddress(name,expected) {
    if (!(name in sym)) reject("missing boot storage: " name)
    emit("EntryMatch " expected " (x4 " le32(sym[name]) ") := entrySame " expected)
}
function descriptorProof(    p,end,o) {
    if (!kernel || !elfReady || elfRW!=elfNum("122000") || elfZero!=elfRW+88 || elfStop!=elfNum("1b7008"))
        reject("unexpected descriptor extent")
    # Recover the file offset from the unique RW PT_LOAD validated by elfMap.
    end=52+32*elfGet(44,2)
    for (p=52;p<end;p+=32)
        if (elfGet(p,4)==1 && elfGet(p+24,4)==6) break
    if (p==end) reject("missing descriptor load")
    o=elfGet(p+4,4)
    descriptorField(p+8,4,"descRW")
    descriptorField(p+16,4,"descFileSize")
    descriptorField(p+20,4,"descMemSize")
    entryPin("__fk_rw",elfRW)
    entryPin("bootGDT",elfRW)
    entryPin("bootDesc",elfRW+40)
    entryPin("bootGDTR",elfRW+56)
    entryPin("bootIDTR",elfRW+66)
    entryPin("bootMX",elfRW+76)
    entryPin("bootUserSP",elfRW+80)
    entryPin("_edata",elfZero)
    entryPin("__bss_start",elfRW+4096)
    entryPin("_end",elfStop)
    descriptorAddress("bootTSS","descTSS")
    descriptorAddress("bootIDT","descIDT")
    descriptorAddress("bootRoot","descRoot")
    descriptorAddress("bootLow","descLow")
    descriptorAddress("bootDir","descDir")
    descriptorAddress("bootHigh","descHigh")
    descriptorAddress("bootMap","descMap")
    descriptorAddress("bootLeaves","descLeaves")
    descriptorAddress("bootStack","descStack")
    descriptorAddress("arena","descStackEnd")
    descriptorField(o,8,"descNull")
    descriptorField(o+8,8,"descKernelCode")
    descriptorField(o+16,8,"descKernelData")
    descriptorField(o+24,8,"descUserData")
    descriptorField(o+32,8,"descUserCode")
    descriptorField(o+40,8,"descTssLow")
    descriptorField(o+48,8,"descTssHigh")
    descriptorField(o+56,10,"descGDTR")
    descriptorField(o+66,10,"descIDTR")
    descriptorField(o+76,4,"descMX")
    descriptorField(o+80,8,"descUserSP")
}
