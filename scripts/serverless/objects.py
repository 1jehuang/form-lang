"""Build the nine SERVICE objects. Reference files are never linker inputs."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import ROOT
from kadmission.objects import build_slot
from kernel.objects import build_leaves
from kernel_artifacts import check_artifacts


def main(directory: Path) -> None:
    sources = build_leaves(directory, ('Reset', 'Dispatch', 'Invoke'))
    subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/kadmission/emit.lean',
                    directory / 'reference', '0', '1'], cwd=ROOT, check=True)
    template = (ROOT / 'scripts/kadmission/transition.form.in').read_text(encoding='ascii')
    for tenant in (0, 1):
        sources.update(build_slot(directory, template, tenant, 0))
    check_artifacts(directory, sources)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
