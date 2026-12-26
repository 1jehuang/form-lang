"""Inert combined synthetic fixture, not physical XPS support."""
if __package__:
    from . import nvme_topology, padded_panel
else:
    import nvme_topology, padded_panel


def command(original: list) -> list:
    # reroute checks every argument and its type. Exclude its boot-only case.
    if type(original) is not list or len(original) != len(nvme_topology._MEDIA):
        raise ValueError('expected secondary namespace fixture')
    result = nvme_topology.reroute(original, 'bridge')
    # A fixed port, not a hotplug bay. With a hotplug reservation OVMF
    # places the synthetic aperture 1 GiB above the required 512 GiB.
    port = 'pcie-root-port,id=up,bus=pcie.0,addr=0x6,chassis=1,slot=6'
    result[result.index(port)] = port + ',hotplug=off'
    result[result.index('-smp') + 1] = '16,sockets=1,cores=16,threads=1'
    return result + ['-device', 'pci-testdev,bus=pcie.0,addr=0x9,membar=256M,membar-backed=on',
                     '-qmp', 'stdio']


def device(buses: list) -> dict:
    return padded_panel._device(buses, 256 << 20)


def threads(cpus: list) -> list:
    """Return guest QOM paths in index order, ignoring host metadata."""
    if type(cpus) is not list or len(cpus) != 16:
        raise ValueError('expected sixteen CPUs')
    paths = {}
    for cpu in cpus:
        if type(cpu) is not dict or type(cpu.get('target')) is not str or cpu['target'] != 'x86_64':
            raise ValueError('invalid CPU target')
        index = cpu.get('cpu-index')
        if type(index) is not int or not 0 <= index < 16 or index in paths:
            raise ValueError('invalid or duplicate CPU index')
        props = cpu.get('props')
        expected = {'socket-id': 0, 'thread-id': 0, 'core-id': index}
        if type(props) is not dict or any(type(props.get(k)) is not int or props[k] != v
                                          for k, v in expected.items()):
            raise ValueError('invalid guest topology')
        path = cpu.get('qom-path')
        if type(path) is not str or not path or path in paths.values():
            raise ValueError('invalid or duplicate CPU path')
        paths[index] = path
    return [paths[i] for i in range(16)]
