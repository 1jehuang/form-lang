"""Closed test-only EFI mode provider. Never changes the regular EFI loader."""
import importlib.util
from pathlib import Path

if __package__:
    from . import efi_kernel as normal, guest_build
else:
    import efi_kernel as normal
    import guest_build


HERE = Path(__file__).resolve().with_name('panel')
_PROFILE = 'e1c0828915a6c32f53d6c570c26024aec2e03d69d3e5915be8ddd805da7fa155'
_APPROVAL = '2144a4a7e7e2c6d26049baac36b74e0fa8bbbb3dd9425fd68e021b96a6e6fe9f'
_ORIGINAL = b'e2e870df39fb38fd26264e1e8daf3c021ccaf5b7dcfe85b4bbe1b38af56e76db'
_FIXTURE = b'e0ca1b4638d96c5745fdf8e0de012e72987d50f9a7df10d9e86794ebb4ef07eb'
_MODULES = ('WallAttach', 'WallMode')
_PLANS = ('WallAttachPlan', 'WallModePlan')


def _copy():
    # The PE writer, work quotation and machine checker all read the same
    # constants. Use a separate module instance, not process-wide overrides
    # or a selectable alternative in the production loader.
    spec = importlib.util.spec_from_file_location(normal.__name__ + '_panel', normal.__file__)
    k = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(k)
    k.PROFILE = _PROFILE
    k.APPROVAL = _APPROVAL
    k.MODULES += _MODULES
    k.DEPS += _PLANS
    # Both RX lengths now end on the same page. The ordinary adapter's
    # RIP-relative load and the data RVA must match exactly.
    k.RX_SIZE, k.RX_FILE = 113915, 0x1be00
    k.DATA_FILE = 0x1c200
    k.LINKED = 7627
    k.WORK['EfiProfile'] = 'ed3f1b395ba36f676b1c1579fe39ba210e6ebac12a5d634574b6e3bcfd665d52'
    return k


def _one(data, old, new):
    normal.require(data.count(old) == 1, 'stale panel fixture')
    return data.replace(old, new)


def _stage(work):
    root = guest_build.snapshot(work)
    original = normal._inputs(root)
    target = root / 'scripts/kernel'
    load = target / 'EfiLoad.form'
    load.write_bytes(_one(load.read_bytes(), b'call efiVideo boot base', b'call efiWall boot base'))
    profile = _one(original[0], _ORIGINAL, _FIXTURE)
    profile = _one(profile, b'efiTable efiVideo pciRoute', b'efiTable efiWall pciRoute')
    # Preserve every ordinary law. The test-only two modules and the
    # replacement call must also match their own independent approval.
    footer = b'contract ' + normal.APPROVAL.encode() + b'\n'
    normal.require(profile.endswith(footer), 'unexpected ordinary approval')
    profile = profile[:-len(footer)] + (HERE / 'Wall.profile').read_bytes()
    profile += b'contract ' + _APPROVAL.encode() + b'\n'
    normal.require(normal.digest(profile) == _PROFILE, 'unexpected test display profile')
    (target / 'EfiProfile.form').write_bytes(profile)
    for name in (*_MODULES, *_PLANS):
        src = HERE / (name + '.form')
        normal.require(src.is_file() and not src.is_symlink(), 'missing display source')
        with (target / src.name).open('xb') as f:
            f.write(src.read_bytes())
    return root


def pair(work, production):
    """Check both profiles once; keep the ordinary and fixture paths distinct."""
    expected = normal._inputs(production)
    root = _stage(work)
    k = _copy()
    normal.require(k._inputs(root)[1:] == expected[1:], 'different checkers for display test')
    ordinary = work / 'ordinary'
    fixture = work / 'fixture'
    ordinary.mkdir()
    fixture.mkdir()
    baseline = normal.loader(production, ordinary)
    loader = k.loader(root, fixture)
    for name in normal.MODULES:
        if name != 'EfiLoad':
            asm = Path('checked') / (name + '.s')
            normal.require((ordinary / asm).read_bytes() == (fixture / asm).read_bytes(),
                           'changed ordinary display peer: ' + name)
    normal.require(normal._inputs(production) == expected, 'production EFI inputs changed')
    return baseline, (loader, k.application)


def build(work, production):
    """Return the synthetic RX and its matching PE writer after both gates."""
    return pair(work, production)[1]
