#!/usr/bin/env python3
"""Source cross-check for TsoDelivery. Run with optional trusted rust-kernel checkout.

Not QEMU or a hardware proof. Compile real runq, spinlock and LAPIC port code
and extracted send/ISR bodies. Execute tasks::pick with a mock halt. Check privileged glue by source
snapshot, not execution. Mutants run in temporary files, never in the checkout.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def function(src, name):
    # Functions here have unindented closing brace relative to the signature.
    matches = re.findall(rf'^( *)((?:[\w"() ]*?\bfn {name}\b[^\n]*\{{\n).*?^\1\}})', src, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f'expected unique function: {name}')
    return matches[0][1]


def ordered(src, *fragments):
    rest = ' '.join(re.sub('//[^\n]*', '', src).split())
    for fragment in fragments:
        if fragment not in rest:
            raise ValueError('missing or reordered: ' + fragment)
        rest = rest.split(fragment, 1)[1]


def glue(tasks, trap, lapic):
    ordered(function(tasks, 'ensure_session'), 's.rq.set_kicker(Some(crate::runq::Kicker { '
            'ipi: kick_cpu, me: hal::percpu::cpu_id, online: hal::percpu::online(), }));',
            's.rq.pin_bsp(k);')
    ordered(function(tasks, 'pick'), 'loop {', 'if let Some(k) = s.rq.pick_next_on(cpu, now) {',
            'return Some(k.0);', 's.unlocked(|| {', 'hal::trap::idle_until_deadline(left)',
            'IDLE_WAKES.fetch_add', '});', 's.bsp_idle = None;')
    ordered(trap, 'IDT.0[crate::percpu::RESCHED_VECTOR as usize] = '
            'IdtEntry::interrupt_gate(isr_resched as *const () as usize, 0);')
    ordered(function(trap, 'isr_resched'), '"test qword ptr [rsp + 8], 3", "jz 2f",',
            '"2:",', '"call {handler}",', 'kpti_iretq!(), handler = sym crate::percpu::handle_resched_ipi,')
    ordered(trap, 'pub(super) fn idle_until_deadline', 'let halt = idle_halt(',
            'asm!("sti", "hlt", "cli", options(nomem, nostack))', 'a.restore_lvt',
            'pub fn idle_until_deadline', 'if x86_64::idle_until_deadline(left_ns)')
    ordered(lapic, 'send_ipi_with(&mut Hw, is_x2apic(), base, dest, low)',
            'pub fn eoi() { write(base(), 0xB0, 0); }')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', type=Path, nargs='?', default=HERE.parents[1] / 'rust-kernel')
    crates = parser.parse_args().kernel.resolve() / 'crates'
    hal, kernel = crates / 'hal/src', crates / 'kernel/src'
    tasks = (kernel / 'linux_abi/tasks.rs').read_text()
    trap = (hal / 'trap.rs').read_text()
    glue(tasks, trap, (hal / 'lapic.rs').read_text())
    try:
        glue(tasks, trap.replace('"sti", "hlt"', '"sti", "nop", "hlt"'), (hal / 'lapic.rs').read_text())
    except ValueError:
        pass
    else:
        raise ValueError('accepted interrupt-window mutant')
    source = (HERE / 'tso-delivery.rs').read_text()
    paths = {m: kernel / (m + '.rs') for m in ('cpu_acct', 'wake_ring', 'runq')}
    paths.update(port=hal / 'lapic.rs', sync=hal / 'sync.rs', spinlock=hal / 'spinlock.rs')
    modules = [f'#[path={json.dumps(str(p), ensure_ascii=False)}] mod {m};' for m, p in paths.items()]
    parts = {'modules': '\n'.join(modules), 'kick_cpu': function(tasks, 'kick_cpu')}
    parts['pick'] = function(tasks, 'pick')
    for const in ('IDLE_SPIN_NS', 'IDLE_BACKSTOP_NS'):
        parts[const], = re.findall(rf'^const {const}: .*?;', tasks, re.M)
    for file, const, names in [('percpu', 'RESCHED_VECTOR', ['send_resched_ipi_charged', 'handle_resched_ipi']),
                               ('tlb', 'MAX_CPUS', ['send_vector'])]:
        text = (hal / (file + '.rs')).read_text()
        parts[const], = re.findall(rf'^pub const {const}: .*?;', text, re.M)
        parts.update({name: function(text, name) for name in names})
    for name, part in parts.items():
        source = source.replace('// @@' + name, part)
    controls = [('kick_cpu, me:', '|_| {}, me:', 'resched ICR'),
                ('0x4000 | vector', '0x4000 | (vector ^ 1)', 'resched ICR'),
                ('crate::lapic::eoi();', '', 'missing EOI'),
                ('return Some(k.0);', 'return Some(k.0 + 1);', 'BSP repick')]
    flags = []
    # Both known interfaces compile the real, unedited pick body. Any other
    # shape fails the ordered check or the compiler, rather than being skipped.
    if 'crate::stats::billing_slot()' in parts['pick']:
        ordered(parts['pick'], 'let billing = crate::stats::billing_slot();',
                's.unlocked(|| {', 's.bsp_idle = None;', 'crate::stats::idle(billing,')
        flags = ['--cfg', 'captured_billing']
        controls.append(('crate::stats::idle(billing,',
                         'crate::stats::idle(crate::stats::billing_slot(),', 'lost idle billing slot'))
    else:
        ordered(parts['pick'], 's.bsp_idle = None;', 'crate::stats::idle(hal::rng::rdtsc()')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'delivery'
        for original, mutant, expected in [('', '', ''), *controls]:
            if original and source.count(original) != 1:
                raise ValueError('mutant site drift: ' + original)
            subprocess.run(['rustc', '--edition=2024', *flags, '-', '-o', binary],
                           input=source.replace(original, mutant), text=True, check=True)
            result = subprocess.run([binary], text=True, capture_output=True, timeout=10)
            if (result.returncode != 0) != bool(expected) or expected not in result.stderr:
                raise ValueError(f'unexpected outcome for {original!r}: {result.stderr}')
    print(f'BSP wake/ICR/ISR/repick: 4 hosted rounds passed, {len(controls)} Rust mutants and STI gap rejected')


if __name__ == '__main__':
    main()
