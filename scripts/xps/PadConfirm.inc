/* Disposable guest only. PadSynaptics.inc supplies the synthetic descriptor
 * and both PadSession transports. Restore the same private RAM addresses at
 * a pending GET_REPORT for independent, repeatable adversarial trials. */
static int testPadConfirm(void) {
    static uint8_t report[853], pending[sizeof tpsState];
    const uint64_t s = (uintptr_t)tpsState;
    psBuildReport(report);
    for (unsigned backend=1; backend<=2; ++backend) {
        if (psCycle(backend,psPendingGet,report)) return __LINE__;
        memcpy(pending,tpsState,sizeof pending);
        /* All 1,020 single-byte alternatives to 04 00 04 03, including
         * high length, reset, wrong Report ID, mouse and reserved modes. */
        for (size_t byte=0; byte<sizeof psReply; ++byte) {
            uint8_t reply[sizeof psReply];
            memcpy(reply,psReply,sizeof reply);
            for (unsigned value=0; value<256; ++value) {
                if (value == psReply[byte]) continue;
                memcpy(tpsState,pending,sizeof pending);
                reply[byte] = value;
                if (tpsTransfer(backend,psQuery,6,reply,4)) return __LINE__;
                /* Fault injection: require active cleanup, not preexisting zeros. */
                memset(tpsState+144,0xa5,48);
                if (psStopped(s,1)) return __LINE__;
            }
        }
        /* A good word must not override a failed transfer, an IRQ instead
         * of completion, a truncated read count or a lost prefix byte. */
        for (unsigned event=0; event<=3; ++event) {
            if (event == 1) continue;
            memcpy(tpsState,pending,sizeof pending);
            if (tpsTransfer(backend,psQuery,6,psReply,4) || psStopped(s,event)) return __LINE__;
        }
        static const unsigned offsets[] = {92,208,216,224};
        for (unsigned i=0; i<4; ++i) {
            if ((backend == 1) != (i == 0)) continue;
            memcpy(tpsState,pending,sizeof pending);
            if (tpsTransfer(backend,psQuery,6,psReply,4)) return __LINE__;
            tpsState[offsets[i]]--;
            if (psStopped(s,1)) return __LINE__;
        }
        if (backend == 1) {
            /* Even a falsely attested short prefix cannot match poison. */
            for (size_t n=0; n<sizeof psReply; ++n) {
                memcpy(tpsState,pending,sizeof pending);
                memcpy(tpsState+400,psReply,n);
                if (psStopped(s,1)) return __LINE__;
            }
        } else {
            memcpy(tpsState,pending,sizeof pending);
            if (tpsBus(psQuery,6,psReply,4,1) || psStopped(s,1)) return __LINE__;  /* no STOP */
            memcpy(tpsState,pending,sizeof pending);
            if (pbiPump(s+192,0,0,0) != 1 || tpsWord(200) != 10) return __LINE__;
            memcpy(tpsState+320,psReply,3);
            if (pbiPump(s+192,0x204,0,3) != 5 || psStopped(s,1)) return __LINE__;  /* early STOP */
        }
        memcpy(tpsState,pending,sizeof pending);
        if (tpsTransfer(backend,psQuery,6,psReply,4) || psEvent(s,1) != 2 ||
            tpsWord(0) != 8 || tpsWord(40) != UINT64_C(0x037707080503) ||
            memcmp(tpsState+128,pending+128,64) || psStopped(s,0)) return __LINE__;
    }
    return 0;
}
