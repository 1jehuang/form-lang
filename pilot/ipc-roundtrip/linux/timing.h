/* Diagnostic only: ticks of the virtual platform timer, not instret. */
static unsigned long ipc_start, ipc_stop;
#define IPC_BEGIN() __asm__ volatile("rdtime %0" : "=r"(ipc_start) :: "memory")
#define IPC_END() do { \
    __asm__ volatile("rdtime %0" : "=r"(ipc_stop) :: "memory"); \
    printf("IPC_BATCH virtual_timer_ticks=%lu\n", ipc_stop - ipc_start); \
} while (0)
