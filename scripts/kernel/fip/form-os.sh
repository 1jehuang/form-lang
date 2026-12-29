#!/bin/bash
# Form OS boot adapter. The publisher installs the trusted adapter beside
# the checked artifacts. Never execute a native application on the host.
set -euo pipefail
export LC_ALL=C PATH=/usr/bin:/bin
readonly stamp=@STAMP@ profile=@PROFILE@ sources=@SOURCES@
readonly stage=@STAGE@ tool=@TOOL@ keys=@KEYS@ reply=@REPLY@
# The installed adapter contains its own input selection. Do not execute
# anything from a checkout just to decide whether that checkout is stale.
# Include the full machine library (the Binder consumes it as a set), the
# index's declared model closure and the additional checked print sources.
source_stamp() (
    cd -P -- "$1" || exit 1
    local member tag tail name
    local inputs=(form bootstrap/{form.sha256,native.elf,host.txt,*.form}
                  FormLang/ModelIndex.form scripts/kernel/{*.form,*.sh,*.awk,linked.sha256}
                  scripts/kernel/access/{*.form,*.awk,check.sh,inputs.sha256}
                  scripts/kernel/machine/{*.form,*.awk,check.sh}
                  scripts/kernel/{tenant,fip}/{*.form,*.sh,*.awk}
                  scripts/kernel/fip/worker.py scripts/kernel/tenant/launcher.sha256 scripts/kprint/inputs.sha256)
    if [[ -d scripts/kernel/recipes ]]; then inputs+=(scripts/kernel/recipes/*.form); fi
    for name in bootstrap FormLang scripts scripts/kernel scripts/kprint scripts/kernel/{tenant,fip,machine,recipes,access}; do
        [[ ! -L $name ]] || exit 1
    done
    for name in FormLang/ModelIndex.form scripts/kernel/access/inputs.sha256 scripts/kprint/inputs.sha256; do
        [[ -f $name && ! -L $name ]] || exit 1
    done
    while read -r tag member tail; do
        [[ $tag == import && $member =~ ^[A-Za-z][A-Za-z0-9_]*$ && -z $tail ]] || exit 1
        inputs+=("FormLang/$member.form")
    done <FormLang/ModelIndex.form || exit 1
    # The access and invariant roots extend (but never replace) the model.
    # Guest files are already in scripts/kernel/*.form above.
    while read -r tag member tail; do
        [[ $tag =~ ^[a-f0-9]{64}$ && $member =~ ^(FormLang|scripts/kernel)/[A-Za-z][A-Za-z0-9_]*[.]form$ && -z $tail ]] || exit 1
        if [[ $member == FormLang/* ]]; then inputs+=("$member"); fi
    done <scripts/kernel/access/inputs.sha256 || exit 1
    while read -r tag member tail; do
        [[ $tag =~ ^[a-f0-9]{64}$ && $member =~ ^(FormLang|scripts/kprint)/[A-Za-z0-9_]+[.][a-z]+$ && -z $tail ]] || exit 1
        inputs+=("$member")
    done <scripts/kprint/inputs.sha256 || exit 1
    for name in "${inputs[@]}"; do [[ -f $name && ! -L $name ]] || exit 1; done
    sha256sum -- "${inputs[@]}" | sha256sum | cut -d' ' -f1
)
# Only the reviewed, unsubstituted template can be used as an input reader.
if [[ $stamp == @* ]]; then
    [[ $# == 1 && $1 == --sources ]] || exit 64
    source_stamp "$PWD"
    exit 0
fi
usage() {
    cat <<'USAGE'
usage: form-os [VM options] [run] [[WEIGHT:]APP ...]
       form-os [VM options] call [WEIGHT:]SERVICE
       form-os [VM options] linux [bindings] -- /absolute/guest/command [args...]
       form-os worker /absolute/pinned-jcode /absolute/private-volume
       form-os workspace-worker /absolute/pinned-jcode /absolute/private-volume
       form-os list | check
VM options: --kvm | --tcg, --memory MiB, --ticks N, --wall-ms N, --output-bytes N, --report
Native is the default. Up to 6 programs share one Form group. WEIGHT is 1..4.
Pipe input on stdin. With a terminal, use --stdin and finish with EOF before boot.
Linux mode starts a separate guest executable; the native group is /bin/fip there.
Both workers require dedicated pipes and KVM. Use the sandbox controller for hosted jobs.
USAGE
}
usage_error() { printf 'form-os: %s\n' "$1" >&2; exit 64; }
fail() { printf 'form-os: %s\n' "$1" >&2; exit 126; }
if [[ ${1-} == --help ]]; then usage; exit 0; fi
argc=$#
vm=()
input=()
if [[ ! -t 0 ]]; then input=(--stdin); fi
while (( $# )); do
    case $1 in
        --stdin) input=(--stdin); shift ;;
        --kvm|--tcg|--report) vm+=("$1"); shift ;;
        --memory|--ticks|--wall-ms|--output-bytes)
            [[ ${2-} =~ ^[0-9]+$ ]] || usage_error "expected a number after $1"
            vm+=("$1" "$2"); shift 2 ;;
        *) break ;;
    esac
done
# Take a private snapshot before checking and pass exactly those bytes to
# the VM. Concurrent publications fail closed rather than mixing images.
root=$(dirname -- "$(readlink -f -- "$0")")
boot=$(mktemp -d "${TMPDIR:-/tmp}/form-os.XXXXXXXX")
trap 'rm -rf -- "$boot"' EXIT
boot=$(cd "$boot" && pwd -P)
files=(form-kernel form-kernel.host.work form-kernel.host.model form-kernel.elf form-kernel.work form-kernel.model form-fip form-fip.work form-fip.model)
for file in "${files[@]}"; do
    [[ -f $root/$file && ! -L $root/$file ]] || fail "missing or indirect $file"
    cp -- "$root/$file" "$boot/"
done
actual=$(cd "$boot" && sha256sum -- "${files[@]}" | sha256sum)
[[ ${actual%% *} == "$stamp" ]] || fail 'image mismatch; rebuild from reviewed inputs'
where='portable artifact; no checkout checked'
if [[ $root == */.lake/serverless ]]; then
    now=$(source_stamp "$root/../..") && [[ $now == "$sources" ]] ||
        fail 'checkout no longer matches this build; rebuild from reviewed inputs'
    where='checkout matched'
fi
case ${1-} in
    worker|workspace-worker)
        (( $# == 3 && argc == 3 )) || usage_error 'worker takes only JCODE and VOLUME'
        # The publisher embeds the pinned bootstrap. Descriptor 0 is never
        # interpreted here. The child replaces itself with the checked host.
        /usr/bin/env -i /usr/bin/python3 -IBS /dev/fd/3 "$$" "$boot" "$2" "$3" "$1" 3<<'WORKER'
@WORKER@
WORKER
        exit $? ;;
    list|check)
        (( $# == 1 )) || usage_error 'unexpected arguments'
        if [[ $1 == list ]]; then
            printf 'run: relay upper lower rot13 mask %s %s %s\ncall: %s\n' "$stage" "$tool" "$keys" "$reply"
        else
            printf 'Form OS image OK: %s\nFIP profile: %s\n' "$stamp" "$profile"
            printf 'Build inputs: %s (%s)\n' "$sources" "$where"
        fi
        exit 0 ;;
    linux)
        # Only explicit, positional bindings before --. The guest program
        # remains an ordinary ELF and never becomes an actor in this group.
        shift
        while (( $# )); do
            case $1 in
                --) break ;;
                --env) (( $# >= 2 )) || usage_error 'missing environment entry'
                    vm+=("$1" "$2"); shift 2 ;;
                --elf|--tree|--file|--dir)
                    (( $# >= 3 )) || usage_error 'missing binding'
                    [[ $2 != /bin/fip ]] || usage_error '/bin/fip is reserved'
                    vm+=("$1" "$2" "$3"); shift 3 ;;
                *) usage_error 'expected a Linux binding or --' ;;
            esac
        done
        [[ ${1-} == -- && ${2-} == /* ]] || usage_error 'linux needs -- /absolute/guest/command'
        "$boot/form-kernel" "${vm[@]}" "${input[@]}" --file /bin/fip "$boot/form-fip" "$@"
        exit $? ;;
esac
# Translate deployment labels only. The Form init rechecks all roles,
# argument counts, priorities and channel rights. No program-path fallback.
args=()
if [[ ${1-} == call ]]; then
    (( $# == 2 )) || usage_error 'call needs one installed service'
    args=(call); shift
else
    if [[ ${1-} == run ]]; then shift; fi
    (( $# <= 6 )) || usage_error 'at most six stream programs'
fi
for arg in "$@"; do
    prefix=
    if [[ $arg == [1-4]:* ]]; then prefix=${arg:0:2}; arg=${arg:2}; fi
    if [[ ${args[0]-} == call ]]; then
        [[ $arg == "$reply" ]] || usage_error 'unknown service'
        role=counter
    else
        case $arg in
            relay|upper|lower|rot13|mask) role=$arg ;;
            "$stage") role=stage ;;
            "$tool") role=first ;;
            "$keys") role=keys ;;
            *) usage_error 'unknown native program; use list or explicit linux mode' ;;
        esac
    fi
    args+=("$prefix$role")
done
"$boot/form-kernel" "${vm[@]}" "${input[@]}" --file /init "$boot/form-fip" -- /init "${args[@]}"
