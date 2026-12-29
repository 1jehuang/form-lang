#!/usr/bin/env bash
# Common checked linker, used by the publisher and the test-only topology.
# The caller supplies a private staging directory with src/ and a reviewed
# architecture digest. This step does not publish or execute the candidate.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$(cd "$1" && pwd)
profile=$2
cd "$work/src"
fail() { echo "FIP: $*" >&2; exit 1; }
# The sole nonpublishing scenario has a fixed, distinct test topology.
# Production always supplies both stock approvals, even for an install.
contract=
declare -A replace=()
if [[ $# == 3 && $3 == --scenario ]]; then
    [[ $profile == 4e3cca7efe67328ec9c0e642d3541ccf1095f1c7c911eb8c9fdd451d74459bba ]] || fail 'unknown fixture'
else
    [[ $# -ge 4 && $3 =~ ^[0-9a-f]{64}$ && $4 =~ ^[0-9a-f]{64}$ ]] || fail 'missing stock approval'
    stock=$3; key=$4; shift 4
    if (( $# == 0 )); then
        [[ $profile == "$stock" ]] || fail 'unexpected stock profile'
        contract=$key
    fi
    for actor in "$@"; do
        case $actor in AppStage|AppTool|AppKeys|AppReply) ;; *) fail 'unknown replacement' ;; esac
        [[ ! -v replace[$actor] ]] || fail 'duplicate replacement'
        replace[$actor]=1
    done
fi

# Check a snapshot, including the evidence and exact compiler we invoke.
# The two adapters only quote data; the propositions are checked by Form.
cp "$root/form" "$work/form"
cp "$here"/{admit,quote}.awk .
mkdir -p "$work/q/machine"
cp "$here"/../machine/{*.form,*.awk,check.sh} "$work/q/machine/"
check_inputs() {
    local host evidence policy
    host=$(cd "$work" && sha256sum -- form)
    if ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "$host") &&
       ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "${host%% *}"); then
        fail 'missing or mismatched form digest'
    fi
    cmp -s "$root/form" "$work/form" || fail 'compiler changed'
    evidence=$(cd "$work/q/machine" && sha256sum -- *.form *.awk check.sh | sha256sum)
    [[ ${evidence%% *} == 0b1be8fef78debba3b853dc3c57faeafd42ba488019a4dc37d36e931c03c12c0 ]] ||
        fail 'missing or changed machine evidence'
    local gate
    gate=$(sha256sum -- "$root/scripts/kernel/check-model.sh")
    [[ $gate == 98e780067d7a38f736cb541c32dab70595eb9d5ea7f0bd4f30908f7befcd3e7b* ]] || fail 'missing or changed work evidence'
    bash "$root/scripts/kernel/check-model.sh" --preflight
    policy=$(sha256sum -- admit.awk quote.awk FpVeneer.form FpWord.form FpAdmission.form | sha256sum)
    [[ ${policy%% *} == c245711c1cf17331b944715b3016262f0bb7fdf62c22a33044d813bc6c5192dd ]] ||
        fail 'missing or changed FIP evidence'
    [[ $(sha256sum -- FipProfile.form) == "$profile  FipProfile.form" ]] ||
        fail 'unexpected FIP architecture'
}
check_inputs
mapfile -t modules < <(awk '$1 == "module" {print $2}' FipProfile.form)
[[ ${modules[0]} == FpEntry && ${modules[1]} == FpTable ]] || fail 'bad module order'
policyFiles=()
for slot in Stage Tool Reply Keys; do
    if [[ -e ${slot}Proof.form ]]; then policyFiles+=("${slot}Proof.form"); fi
done
awk -v contract="$contract" -f admit.awk FipProfile.form "${policyFiles[@]}" "${modules[@]/%/.form}"

cp -- *.form "$work/q/"
architecture="2:$profile${contract:+:$contract} ${modules[*]}"
if (( ${#replace[@]} )); then
    # A reviewed app package can replace only its own assembly. The caller
    # has authenticated the exact interface, proof and implementation.
    # Use the same compiler and ordered inventory for the immutable base.
    mkdir "$work/base"
    if ! "$work/form" --assembly-set --architecture "2:$stock:$key ${modules[*]}" \
            "$work/stock/FpEntry.form" "$work/base" >"$work/base.log" 2>&1; then
        tail -10 "$work/base.log" >&2
        fail 'stock contract rejected'
    fi
fi
# Compile the entire selected topology from one authenticated snapshot.
if ! "$work/form" --assembly-set --architecture "$architecture" FpEntry.form "$work" >"$work/log"; then
    tail -10 "$work/log" >&2
    fail 'profile rejected'
fi
sed -n '/^target=x86-64-system /,$p' "$work/log" >"$work/form-fip.work"
for name in "${modules[@]}"; do
    if (( ${#replace[@]} )) && [[ ! -v replace[$name] ]]; then
        cmp -s "$work/base/$name.s" "$work/$name.s" || fail "package changed $name"
    fi
    as --64 -o "$work/$name.o" "$work/$name.s"
    # The legacy machine quoter expects the bare directive. Strip just
    # the profile annotation; not one executable statement is rewritten.
    sed 's/^system implements FipProfile$/system/' "$name.form" >"$work/q/$name.form"
done
(
    cd "$work"
    ld -z noexecstack -o form-fip "${modules[@]/%/.o}"
    sha256sum -- form-fip form-fip.work >candidate.sha256
    TMPDIR=$work bash "$root/scripts/kernel/check-model.sh" form-fip form-fip.work form-fip.model
    sha256sum -- form-fip.model >>candidate.sha256
    IFS=,
    TMPDIR=$work bash q/machine/check.sh "$work/form" linux "$work/form-fip" "${modules[*]}" \
        2>&1 | tee coverage
    # Closed partition: one proposition per generated row and exactly the
    # prefix covered by the Form veneer witness below. No other raw gap.
    awk -v procs="$(awk '$1=="proc"{n++} END{print n}' src/FipProfile.form)" '
      / assembly bytes$/ && NF >= 11 {
          images++; rows=$(NF-7)
          if ($(NF-9) != procs || $(NF-2) != 87) bad=1
      }
      /^Form: checked [0-9]+ linked machine propositions$/ { receipts++; linked=$3 }
      END {exit (bad || images != 1 || receipts != 1 || !rows || linked != rows)}
    ' coverage || fail 'incomplete linked code coverage'
)
# Check the trusted startup, stack pivot and two syscall veneers on the
# very same linked bytes, including both call displacements.
nm -n "$work/form-fip" >"$work/names"
od -An -v -tx1 "$work/form-fip" | awk -v names="$work/names" -f quote.awk >CheckVeneer.form
"$work/form" --check CheckVeneer.form >"$work/veneer.log"
grep -Fxq 'checked linkedVeneer by term' "$work/veneer.log" || fail 'missing veneer evidence'
check_inputs
(cd "$work" && sha256sum -c candidate.sha256)
