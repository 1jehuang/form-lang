; Four pattern lanes. One 64-column block per call. Each text position has
; two incoming horizontal differences, replaced by that block's outgoing bits.
target triple = "x86_64-unknown-linux-gnu"

define void @llvm_sweep(ptr readonly %text, i64 %n, ptr readonly %profile,
                        ptr noalias %carry, ptr noalias %out) {
entry:
  %empty = icmp eq i64 %n, 0
  br i1 %empty, label %done, label %step
step:
  %i = phi i64 [0, %entry], [%next, %step]
  %pv = phi <4 x i64> [splat (i64 -1), %entry], [%newp, %step]
  %mv = phi <4 x i64> [zeroinitializer, %entry], [%newm, %step]
  %cp = getelementptr i8, ptr %text, i64 %i
  %c = load i8, ptr %cp
  %index = zext i8 %c to i64
  %address = getelementptr <4 x i64>, ptr %profile, i64 %index
  %eq = load <4 x i64>, ptr %address, align 8
  %hp = getelementptr [2 x <4 x i64>], ptr %carry, i64 %i
  %hn = getelementptr <4 x i64>, ptr %hp, i64 1
  %pin = load <4 x i64>, ptr %hp, align 8
  %nin = load <4 x i64>, ptr %hn, align 8
  %xv = or <4 x i64> %eq, %mv
  %e = or <4 x i64> %eq, %nin
  %a = and <4 x i64> %e, %pv
  %b = add <4 x i64> %a, %pv
  %d = xor <4 x i64> %b, %pv
  %xh = or <4 x i64> %d, %e
  %mh = and <4 x i64> %xh, %pv
  %u = or <4 x i64> %xh, %pv
  %notu = xor <4 x i64> %u, splat (i64 -1)
  %ph = or <4 x i64> %notu, %mv
  %pout = lshr <4 x i64> %ph, splat (i64 63)
  %nout = lshr <4 x i64> %mh, splat (i64 63)
  store <4 x i64> %pout, ptr %hp, align 8
  store <4 x i64> %nout, ptr %hn, align 8
  %ps = shl <4 x i64> %ph, splat (i64 1)
  %ms = shl <4 x i64> %mh, splat (i64 1)
  %p = or <4 x i64> %ps, %pin
  %m = or <4 x i64> %ms, %nin
  %newm = and <4 x i64> %xv, %p
  %v = or <4 x i64> %xv, %p
  %notv = xor <4 x i64> %v, splat (i64 -1)
  %newp = or <4 x i64> %notv, %m
  %next = add i64 %i, 1
  %end = icmp eq i64 %next, %n
  br i1 %end, label %done, label %step
done:
  %pos = phi <4 x i64> [splat (i64 -1), %entry], [%newp, %step]
  %neg = phi <4 x i64> [zeroinitializer, %entry], [%newm, %step]
  %out2 = getelementptr <4 x i64>, ptr %out, i64 1
  store <4 x i64> %pos, ptr %out, align 8
  store <4 x i64> %neg, ptr %out2, align 8
  ret void
}
