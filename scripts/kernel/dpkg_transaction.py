"""Guest-only offline dpkg lifecycle for the pinned Debian and Ubuntu images."""
import hashlib


# Run as PID 1 in a disposable guest. No repository, hooks or maintainer scripts.
# --refuse-unsafe-io cancels the Debian container's unsafe-io default. Keep the
# normal dpkg-deb ./ control directory: unpacking it exercises mkdir on dot.
WORKLOAD = r'''set -eu
export LC_ALL=C PATH=/usr/sbin:/usr/bin:/sbin:/bin HOME=/tmp TMPDIR=/tmp TZ=UTC0
[ "$$" -eq 1 ]
. /etc/os-release
case "$ID" in debian|ubuntu) ;; *) exit 60 ;; esac
printf 'os=%s:%s pid=%s\n' "$ID" "$VERSION_ID" "$$"
cd /tmp
mkdir form-dpkg-cycle
cd form-dpkg-cycle
root=$PWD/root
pkg=form-dpkg-cycle
dir=usr/share/$pkg
mkdir -p "$root/var/lib/dpkg"
: >"$root/var/lib/dpkg/status"
base=$(sha256sum /var/lib/dpkg/status)
query() {
    dpkg-query --root="$root" -W -f='${Package}:${Version}:${Architecture}:${Status}\n' "$pkg"
}
change() {
    dpkg --root="$root" --log="$PWD/dpkg.log" --refuse-unsafe-io "$@" >/dev/null
}
absent() {
    rc=0
    query >/dev/null 2>&1 || rc=$?
    [ "$rc" -eq 1 ]
    [ ! -e "root/$dir/data" ]
    [ ! -s "$root/var/lib/dpkg/status" ]
    printf 'absent=%s\n' "$rc"
}
absent
for version in 1.0-1 1.0-2; do
    mkdir -p "$version/DEBIAN" "$version/$dir"
    printf '%s\n' "Package: $pkg" "Version: $version" 'Architecture: all' \
        'Maintainer: Form Test <test@example.invalid>' 'Description: local data only' \
        >"$version/DEBIAN/control"
    printf 'version:%s\000%s\377\n' "$version" "$1" >"$version/$dir/data"
    if [ "$version" = 1.0-1 ]; then
        printf '%s\n' "$1" >"$version/$dir/obsolete"
    fi
    dpkg-deb -Znone --build "$version" "$version.deb" >/dev/null
    change --install "$version.deb"
    query
    sha256sum "root/$dir/data"
    if [ "$version" = 1.0-1 ]; then
        [ "$(cat "root/$dir/obsolete")" = "$1" ]
    else
        [ ! -e "root/$dir/obsolete" ]
    fi
done
change --purge "$pkg"
absent
[ "$(sha256sum /var/lib/dpkg/status)" = "$base" ]
printf 'FORM CONTROL DONE\n'
'''


def expected(name, token):
    release = {'debian': '13', 'ubuntu': '24.04'}[name]
    output = f'os={name}:{release} pid=1\nabsent=1\n'
    for version in ('1.0-1', '1.0-2'):
        blob = f'version:{version}\0{token}'.encode('ascii') + b'\xff\n'
        output += f'form-dpkg-cycle:{version}:all:install ok installed\n'
        output += f'{hashlib.sha256(blob).hexdigest()}  root/usr/share/form-dpkg-cycle/data\n'
    return (output + 'absent=1\nFORM CONTROL DONE\n').encode('ascii')
