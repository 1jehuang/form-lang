"""Build the nine SERVICE objects and link the paired guest. Reference files are never linker inputs."""
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import ROOT
from kadmission.objects import build_slot
from kernel.objects import build_leaves
from kernel_artifacts import check_artifacts


def main(directory: Path) -> None:
    if any(directory.iterdir()):
        raise FileExistsError('expected an empty private SERVICE build directory')
    sources = build_leaves(directory, ('Reset', 'Dispatch', 'Invoke'))
    subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/kadmission/emit.lean',
                    directory / 'reference', '0', '1'], cwd=ROOT, check=True)
    template = (ROOT / 'scripts/kadmission/transition.form.in').read_text(encoding='ascii')
    for tenant in (0, 1):
        sources.update(build_slot(directory, template, tenant, 0))
    quota = [f'kadmission_{tenant}_0_{op}' for tenant in (0, 1)
             for op in ('dispatch', 'finish', 'reserve')]
    if set(sources) != {'reset', 'dispatch', 'invoke', *quota}:
        raise ValueError('unexpected SERVICE object inventory')
    check_artifacts(directory, sources)

    # Keep the link order pinned. No glob may select extra objects or references.
    boot = ROOT / 'scripts/formboot'
    service = ROOT / 'scripts/serverless'
    shutil.copy(service / 'lifecycle.inc', directory)
    shutil.copy(service / 'payload.inc', directory / 'fixture.inc')
    shutil.copy(directory / 'invoke.o', directory / 'payload.o')
    subprocess.run(['as', '--64', '--defsym', 'SERVICE=1', '-I', boot, '-o', 'boot.o', boot / 'boot.S'],
                   cwd=directory, check=True)
    subprocess.run(['ld', '-m', 'elf_x86_64', '-z', 'max-page-size=4096', '-T', boot / 'kernel.ld',
                    '-o', 'kernel', 'boot.o', 'dispatch.o', 'reset.o', 'payload.o',
                    *(name + '.o' for name in quota)], cwd=directory, check=True)
    subprocess.run(['objcopy', '-O', 'elf32-i386', 'kernel', 'paired.elf'], cwd=directory, check=True)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
