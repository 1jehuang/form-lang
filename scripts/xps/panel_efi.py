"""Closed test-only EFI mode provider. Never changes the regular EFI loader."""
import importlib.util
from pathlib import Path

if __package__:
    from . import efi_kernel as normal, guest_build
else:
    import efi_kernel as normal
    import guest_build


HERE = Path(__file__).resolve().with_name('panel')
_PROFILE = 'f2c712540074e1b231dd6818c7d2994a6b2b9bf63a4b13121c59879a2527ef9a'
_APPROVAL = 'a9e860759a3a863e6016abcbaa1be5d654ecf5284a0010a230deb754cbb4f799'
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
    # Only the fixture's RIP-relative load at 0x109a moves to the next data page.
    k.ADAPTER = '6b04b0bd5f3f8513244d1db73981bfcd8d192d3eb9348e5b3acb589fde84bc88'
    k.RX_SIZE, k.RX_FILE = 111180, 0x1b400
    k.DATA_RVA, k.DATA_FILE = 0x1d000, 0x1b800
    k.LINKED = 7455
    k.WORK['EfiProfile'] = '992c68ee2da2492ff1dcfb031a65f803ff1cc83ba71075cbed190310584ab253'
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
