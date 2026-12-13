"""Fail startup before accepting clients if either pre-provisioned store is unsafe."""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'serverless'))
from anchor import check_private


def check(accounts, anchors):
    for path in (accounts, anchors):
        if not path.is_absolute() or path.resolve(strict=True) != path:
            raise ValueError('expected absolute canonical storage paths')
        check_private(path, directory=True)
        if not os.access(path, os.R_OK | os.W_OK | os.X_OK):
            raise PermissionError('inaccessible storage')
    if (accounts.is_relative_to(anchors) or anchors.is_relative_to(accounts)
            or accounts.samefile(anchors)):
        raise ValueError('expected independent storage directories')


if __name__ == '__main__':
    check(Path(sys.argv[1]), Path(os.environ['FORM_ANCHOR_ROOT']))
