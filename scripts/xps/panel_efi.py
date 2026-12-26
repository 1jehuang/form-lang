"""Closed test-only EFI mode provider. Never changes the regular EFI loader."""
import importlib.util
from pathlib import Path

if __package__:
    from . import efi_kernel as normal, guest_build
else:
    import efi_kernel as normal
    import guest_build


HERE = Path(__file__).resolve().with_name('panel')
_PROFILE = '8e25d9cb16cead40f1c0eb8674259946f93e4954bc7d89ff39a4d4506246b90d'
_APPROVAL = 'c1492458b62002b69ec14a6802fd252a592ed366d6ffbc750981f000bfda922c'
_ORIGINAL = b'35e6d50313b8b0772eec0631c31ec2aa0057b0a09d778eda0725916890a7dfa1'
_FIXTURE = b'ac7f8807ff977b9324e7741a057fca3de1f1c761110c651e38e949bd099c29f8'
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
    k.ADAPTER = '66f7a5b6e24ea1b0b22fbc0411af8f808099fc58c2f089d0b41fc1aebaf1b318'
    k.RX_SIZE, k.RX_FILE = 110540, 0x1b000
    k.DATA_RVA, k.DATA_FILE = 0x1c000, 0x1b400
    k.LINKED = 7414
    k.WORK['EfiProfile'] = '8a1324e077c4e04c34c70d690b24176192215571227abfe5c3a8674b36318197'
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
