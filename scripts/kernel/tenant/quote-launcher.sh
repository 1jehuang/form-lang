#!/usr/bin/env bash
# Private staging only: both the machine and resource gates consume this
# one source partition. The caller authenticates src/ before invocation.
set -euo pipefail
export LC_ALL=C
mapfile -t modules < <(awk '$1=="module" {print $2}' src/BanksProfile.form)
[[ ${#modules[@]} == 33 ]]
# The existing independent Linux reader takes a bare `system` and names
# the embedded _start symbols by the following unit (Seal, Pack). Group
# each adjacent raw prefix with its unit only for quotation. No executable
# statement, import dependency or instruction is generated here.
cp src/*.form q/
roots=()
prefix=()
for m in "${modules[@]}"; do
    case $m in
        RunHost|BindHost|MonitorHost|SealHost|PackHost)
            prefix=("src/$m.form"); continue ;;
    esac
    units=("${prefix[@]}" "src/$m.form")
    awk '$1=="import" && !seen[$0]++ {print}' "${units[@]}" >"q/$m.form"
    echo system >>"q/$m.form"
    sed '/^import /d; /^system implements BanksProfile$/d' "${units[@]}" >>"q/$m.form"
    roots+=("$m")
    prefix=()
done
(( ${#prefix[@]} == 0 && ${#roots[@]} == 28 ))
(IFS=,; echo "${roots[*]}") >roots
