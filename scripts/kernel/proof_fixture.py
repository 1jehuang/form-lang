"""Resolve proof declarations for coordinated source/plan mutation tests."""


def plan_name(profile, segment):
    """Find the unique entry or loop cut; cut names need not be P_<proc>_<label>."""
    matches = []
    for line in profile.splitlines():
        match line.split():
            case ['flow', proc, name, *_] if segment == proc:
                matches.append(name)
            case ['cut', proc, label, name, *_] if segment == proc + '_' + label:
                matches.append(name)
    if len(matches) != 1:
        raise ValueError(f'expected one plan for {segment}, found {matches}')
    return matches[0]
