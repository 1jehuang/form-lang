#!/usr/bin/env bash
# One linker for the standalone ELF, the Form OS publisher and application
# installs. Only the fixed actor slots below are replaceable. The outer OS
# publisher supplies the private directory containing the admitted kernel.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
os=false
if [[ ${1-} == --os ]]; then
    [[ $# -ge 3 && $2 =~ ^[0-9a-f]{64}$ ]] || { echo 'FIP: expected source seal and private image directory' >&2; exit 2; }
    os=true; sources=$2; shift 2
fi
out=${1:-$here/../../../.lake/serverless}
if (( $# )); then shift; fi
# Preserve the original one-package Stage invocation.
if (( $# == 2 )); then set -- stage=stage "$@"; fi
if (( $# % 3 != 0 || $# > 12 )); then
    echo 'usage: build.sh [OUT [SLOT=NAME PACKAGE REVIEWED_SHA256]...]' >&2
    exit 2
fi
fail() { echo "FIP: $*" >&2; exit 1; }
mkdir -p -- "$out"
out=$(cd -- "$out" && pwd)
work=$(mktemp -d "$out/.fip.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/src"
cp "$here"/*.form "$work/src/"
profile=c59817677d0954e7ff8d8e58f7461e0f0fda706a3db1553d4756d98541368ac0
contract=c34b7a555b7cb771bf542a5af6df82ce7b5e55bd3b91a314ce5b9f4ad97356f1
original() (
    cd "$1"
    [[ $(sha256sum -- FipProfile.form) == "$profile  FipProfile.form" ]] || fail 'architecture digest mismatch'
)
original "$work/src"
slots=()
if (( $# )); then
    # An operator selects new contracts for specific actors. Never assign
    # the stock key to that different program. Keep the sealed base for a
    # full independent replay, including actors about to be replaced.
    cp -R -- "$work/src" "$work/stock"
    [[ $(tail -n1 "$work/src/FipProfile.form") == "contract $contract" ]] || fail 'stock contract missing'
    sed '$d' "$work/stock/FipProfile.form" >"$work/src/FipProfile.form"
fi
declare -A labels=([stage]=stage [tool]=first [keys]=keys [reply]=counter)
declare -A approved=() replaced=()
while (( $# )); do
    [[ $1 == *=* ]] || fail 'expected slot=name'
    key=${1%%=*} label=${1#*=} package=$2 reviewed=$3
    shift 3
    case $key in stage|tool|keys|reply) ;; *) fail 'unknown package slot' ;; esac
    [[ $label =~ ^[a-z][a-z0-9-]{0,30}$ ]] || fail 'invalid application name'
    [[ -z ${approved[$key]-} ]] || fail 'duplicate slot'
    case $label in
        stage|first|keys|counter) [[ $label == "${labels[$key]}" ]] || fail 'reserved application name' ;;
    esac
    [[ $reviewed =~ ^[0-9a-f]{64}$ ]] || fail "missing $key approval"
    slot=${key^}
    module=App$slot
    slots+=("$module")
    files=("$module.form" "${slot}Proof.form" "$slot.profile")
    for file in "${files[@]}"; do
        input="$package/$file"
        [[ -f $input && ! -L $input ]] || fail "expected regular $key files"
        head -c 65537 -- "$input" >"$work/src/$file"
        [[ $(wc -c <"$work/src/$file") -le 65536 ]] || fail "$key file too large"
        tr -d '\012\040-\176' <"$work/src/$file" | cmp -s /dev/null - || fail "non-ASCII $key file"
        replaced[$file]=1
    done
    (
        cd "$work/src"
        pin=$(sha256sum -- "${files[@]}" | sha256sum)
        [[ ${pin%% *} == "$reviewed" ]] || fail "$key digest mismatch"
        # Replace a single procedure with its exact four-line contract.
        # No operator approval may change the gate interpreter or give IO.
        [[ -s ${slot}Proof.form ]] || fail "missing $key proof"
        awk -v slot="$slot" '
            NR==1 && $0 ~ ("^module App" slot " [0-9a-f]+$") {next}
            NR==2 && index($0, "proc run" slot " 1 ")==1 {next}
            NR==3 && $0=="flow run" slot " Plan_run" slot {next}
            NR==4 && index($0, "law confined_run" slot " : ")==1 {next}
            {exit 1} END {if (NR!=4) exit 1}' "$slot.profile" || fail "invalid $key interface"
        awk -v name="$module" -v file="$slot.profile" '
            $1=="module" {
                skip=($2==name)
                if(skip) {
                    found++
                    while ((getline line < file)>0) print line
                    close(file)
                }
            }
            !skip {print}
            END {if(found!=1)exit 1}' FipProfile.form >next
        mv -T next FipProfile.form
    )
    approved[$key]=$reviewed
    labels[$key]=$label
done
# Never shadow a command, a fixed program or another installed name.
declare -A taken=()
for label in linux worker workspace-worker run call list check relay upper lower rot13 mask "${labels[@]}"; do
    [[ -z ${taken[$label]-} ]] || fail "duplicate or reserved application name: $label"
    taken[$label]=1
done
composed=$(sha256sum -- "$work/src/FipProfile.form")
bash "$here/link.sh" "$work" "${composed%% *}" "$profile" "$contract" "${slots[@]}"
original "$here"
for file in "$here"/*.form; do
    name=${file##*/}
    if [[ $name == FipProfile.form || -n ${replaced[$name]-} ]]; then continue; fi
    cmp -s "$file" "$work/src/$name" || fail "$name changed during build"
done
if $os; then
    # The installed adapter is the trusted local record. It pins the kernel,
    # measured work report, host launcher and group together. Only canonical
    # hex, digits and the restricted display labels reach the template.
    cp -- "$here/form-os.sh" "$work/adapter"
    [[ $(cd "$work" && sha256sum -- adapter) == 'b54966911156cf5f68b8fc766274f1dcd75f0472cd4e88d9fa38081e36c3e899  adapter' ]] ||
        fail 'changed OS adapter'
    cp -- "$here/worker.py" "$work/worker.py"
    [[ $(cd "$work" && sha256sum -- worker.py) == 'f4c9f94178b746540994f54c366824bb6a6313a854b99023a0602eb4c7de2d86  worker.py' ]] ||
        fail 'changed worker bootstrap'
    [[ $(cd "$here/../../.." && bash "$work/adapter" --sources) == "$sources" ]] ||
        fail 'checkout differs from supervisor inputs'
    mkdir "$work/boot"
    for file in form-kernel form-kernel.host.work form-kernel.host.model form-kernel.elf form-kernel.work form-kernel.model; do
        [[ -s $out/$file && ! -L $out/$file ]] || fail "missing OS artifacts: $file"
        cp -- "$out/$file" "$work/boot/"
    done
    cp -- "$work/form-fip" "$work/form-fip.work" "$work/form-fip.model" "$work/boot/"
    stamp=$(cd "$work/boot" && sha256sum -- form-kernel form-kernel.host.work form-kernel.host.model form-kernel.elf form-kernel.work form-kernel.model form-fip form-fip.work form-fip.model | sha256sum)
    # Embed the checked snapshot verbatim inside the quoted here-document.
    # No unpinned checkout or Python module is consulted by the installed command.
    (cd "$work" && sed -e "s/@SOURCES@/$sources/g" -e "s/@STAMP@/${stamp%% *}/g" -e "s/@PROFILE@/${composed%% *}/g" \
        -e "s/@STAGE@/${labels[stage]}/g" -e "s/@TOOL@/${labels[tool]}/g" \
        -e "s/@KEYS@/${labels[keys]}/g" -e "s/@REPLY@/${labels[reply]}/g" \
        -e '/^@WORKER@$/ {r worker.py' -e 'd' -e '}' adapter >form-os)
    sed -n "/3<<'WORKER'\$/,/^WORKER\$/p" "$work/form-os" | sed '1d;$d' | cmp -s - "$work/worker.py" ||
        fail 'incomplete worker bootstrap'
    bash -n "$work/form-os"
    chmod 755 "$work/form-os"
fi
mv -T -- "$work/form-fip.model" "$out/form-fip.model"
mv -T -- "$work/form-fip.work" "$out/form-fip.work"
mv -T -- "$work/form-fip" "$out/form-fip"
if $os; then mv -T -- "$work/form-os" "$out/form-os"; fi
printf 'Built Form isolated processes: %s/form-fip\n' "$out"
