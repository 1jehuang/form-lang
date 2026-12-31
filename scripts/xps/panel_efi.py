"""Closed test-only EFI mode provider. Never changes the regular EFI loader."""
import importlib.util
from pathlib import Path

if __package__:
    from . import efi_kernel as normal, guest_build
else:
    import efi_kernel as normal
    import guest_build


HERE = Path(__file__).resolve().with_name('panel')
_PROFILE = '2c689e5367b6ddd1a26af083a7e88f3380185b24de8c203987923d4fe8cfe239'
_APPROVAL = '92f7ce7880b244b47137144baf273218562ad83543248aa11f37959be395f456'
_ORIGINAL = b'3e62c0a7ed1c99af05e54f4425820bdfb83f2e60667ea4371dbaaa6415c3d3eb'
_FIXTURE = b'3695dbf47d3b87ffd4e1285f10e5bf0481fd01478152989ae5eae5e92f3f0336'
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
    # Appending the two providers crosses a page boundary. The checked
    # RIP-relative packageAddress displacement differs from production.
    k.RX_SIZE, k.RX_FILE = 127544, 0x1f400
    k.DATA_RVA, k.DATA_FILE = 0x21000, 0x1f800
    k.ADAPTER = 'dc092c816bffc2dbe373e7ba3b8aa34b2c13e7e31467ab9a2cf5840ac1d61caf'
    k.LINKED = 8322
    k.WORK['EfiProfile'] = 'a332c2b0a82420c055b7a4479e0699964fdc120ae4a9b1b5cf187d0d3d8825b1'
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
