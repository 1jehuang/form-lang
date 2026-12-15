/* Developer fixture for the single-vCPU resident witness only. */
#include <qemu-plugin.h>
#include <stdio.h>
#include <string.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

static uint64_t ready, stage, scrub, invoke, wrapper;
static bool second;

static void increment(unsigned cpu, void *counter)
{
    ++*(uint64_t *)counter;
}

/* form_reset is shared. Only the call inside the second scrub owns it. */
static void begin_second(unsigned cpu, void *unused)
{
    second = true;
    ++scrub;
}

static void reset_body(unsigned cpu, void *unused)
{
    if (second)
        ++scrub;
}

static void reset_ret(unsigned cpu, void *unused)
{
    reset_body(cpu, unused);
    second = false;
}

static void translate(struct qemu_plugin_tb *tb, void *unused)
{
    size_t n = qemu_plugin_tb_n_insns(tb);
    for (size_t i = 0; i < n; ++i) {
        struct qemu_plugin_insn *insn = qemu_plugin_tb_get_insn(tb, i);
        uint64_t pc = qemu_plugin_insn_vaddr(insn);
        qemu_plugin_vcpu_udata_cb_t cb = increment;
        void *counter = NULL;
        if (0x11ec40 <= pc && pc < 0x11ecee)
            counter = &ready;
        else if (0x11e6cb <= pc && pc <= 0x11e70e)
            counter = &stage;
        else if (pc == 0x11e727)
            cb = begin_second;
        else if (0x11e713 <= pc && pc <= 0x11e77c)
            counter = &scrub;
        else if (0x1006c0 <= pc && pc <= 0x100723)
            cb = pc == 0x100723 ? reset_ret : reset_body;
        else if (0x200030 <= pc && pc < 0x2001a1)
            counter = &invoke;
        else if (pc == 0x200000 || pc == 0x2001a1 || pc == 0x200005)
            counter = &wrapper;
        else
            continue;
        qemu_plugin_register_vcpu_insn_exec_cb(insn, cb, QEMU_PLUGIN_CB_NO_REGS, counter);
    }
}

static void report(void *unused)
{
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           ready, stage, scrub, invoke, wrapper);
    fflush(stdout);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info,
                                          int argc, char **argv)
{
    if (argc || !info->system_emulation || info->system.max_vcpus != 1 ||
        strcmp(info->target_name, "x86_64"))
        return -1;
    qemu_plugin_register_vcpu_tb_trans_cb(id, translate, NULL);
    qemu_plugin_register_atexit_cb(id, report, NULL);
    return 0;
}
