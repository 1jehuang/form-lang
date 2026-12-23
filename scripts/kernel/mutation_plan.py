"""Test-only selectors for paired instruction and proof mutations."""


def plan_name(profile, segment):
    """Resolve a procedure or procedure_cut, independent of label compaction."""
    proc, sep, cut = segment.partition('_')
    prefix = f'cut {proc} {cut} ' if sep else f'flow {proc} '
    name, = [line[len(prefix):].split()[0] for line in profile.splitlines()
             if line.startswith(prefix)]
    return name
