"""Copy and fallocate timestamp effects: real cuts and independent denial laws."""
import os
from pathlib import Path
import shutil
import tempfile

from test_compiler_mtime_contract import KERNEL, edit, positive, reject, repin, source_cases


def paired(work, module, law, source_change, plan_change):
    source = work / (module + '.form')
    plan = work / (module + 'Flow.form')
    body, flow = source.read_text(), plan.read_text()
    source.write_text(edit(body, *source_change))
    plan.write_text(edit(flow, *plan_change))
    reject(repin(work, module), law)
    source.write_text(body)
    plan.write_text(flow)


def dropped(work, module, call):
    source = work / (module + '.form')
    body = source.read_text()
    source.write_text(edit(body, call, ''))
    result = repin(work, module)
    source.write_text(body)
    if result.returncode != 1 or result.stderr != 'undeclared or mismatched architecture call or procedure\n':
        raise AssertionError((module, call, result.stderr))
    print('rejected missing', module, call, flush=True)


def exercise(work):
    for source in KERNEL.glob('*.form'):
        shutil.copyfile(source, work / source.name)
    positive(work, 'Storage', 'ArchFlow_storageCopy_chunk', 'ArchFlow_storageCopy_grow',
             'ArchFlow_storageExtend', 'ArchLaw_StoragePreservesExtent', 'ArchLaw_StorageSealed')
    positive(work, 'Pipe', 'ArchFlow_pipeMove_regular', 'ArchFlow_pipeMove_sealedTarget',
             'ArchLaw_PipeSealed')
    # Success has exact flow contracts. Independent seal laws constrain the earlier cut.
    for module, proc, cut in [('Storage', 'storageCopy', 'grow'), ('Pipe', 'pipeMove', 'regular')]:
        dropped(work, module, 'call stampAdvance dst 2')
        source_cases(work, module, proc, [
            ('call stampAdvance dst 2', replacement, proc + '_' + cut)
            for replacement in ('call stampAdvance src 2', 'call stampAdvance dst 1')
        ])
        paired(work, module, module + 'Sealed',
               ('call memWrite dst', 'call memWrite src'),
               ('memWrite dst (fun', 'memWrite src (fun'))
    dropped(work, 'Storage', 'call stampAdvance node 2')
    noop = ('if size <= old goto done', 'if size <= old goto changed')
    denied = ('result = call memWrite node\nif result != 0 goto failed',
              'result = call memWrite node\nif result != 0 goto changed')
    source_cases(work, 'Storage', 'storageExtend', [
        (old, new, 'storageExtend') for old, new in [
            noop, denied, ('if mode == 0 goto changed', 'if mode != 0 goto changed'),
            ('call stampAdvance node 2', 'call stampAdvance node 1'),
            ('result = call fdResize node size\nif result != 0 goto failed',
             'result = call fdResize node size\nif result != 0 goto changed'),
        ]
    ])
    stamp = '(stampAdvance node (lit 0x2) (fun (stamped : V) => done))'
    paired(work, 'Storage', 'StoragePreservesExtent', noop,
           ('(ret rc))) done);', '(ret rc))) ' + stamp + ');'))
    paired(work, 'Storage', 'StoragePreservesExtent', denied,
           ('(ret rc))) done);', stamp + ')) done);'))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp))
