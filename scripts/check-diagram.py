#!/usr/bin/env python3
"""Check the renderer and its proof clients. This is not release admission."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
# Name the obligations, not just the files. Removing a theorem can leave
# a perfectly well-typed module that no longer establishes the claim.
PROOFS = {
    'Verified': 'd_legible_iff d_price_exact d_witness_legible d_chosen_best d_svg_bytes '
                'filter_sound d_reject_iff d_checked_iff',
    'CheckTests': 'dcv_test_tags_touch dcv_test_crossing dcv_test_shared',
    'LegibilityTests': 'dsm_test_split dbw_past_near dst_test_short_fork dcw_test_tangent '
                       'djv_test_plus djv_test_duplicate',
    'IntentTests': 'dit_before dit_up dit_marker_tie dit_too_close dit_clear',
    'RankTest': 'drk_forward drk_join_forward drk_fallback',
    'Optimal': 'd_candidates_iff d_solve_iff d_solve_none d_every_order',
    'Ports': 'dpt_build_normal dpt_build_tight',
    'Minimax': 'dq_joint_lower d_query_minimax d_probe_run d_probe_cap',
    'AdversaryTests': 'dqa_split_no_joint dqa_split_counterexample',
    'GlobalSamples': 'd_global_iff_covered d_tiny_global d_chain_global',
    'ShortcutTests': 'd_shortcut_reads d_shortcut_exhaustive d_shortcut_winner d_shortcut_output '
                     'd_shortcut_legible d_shortcut_not_global',
    'LeadingSamples': 'd_retry_leading d_build_leading',
    'RetrySample': 'd_retry_floor d_retry_score d_retry_global',
    'BuildCompare': 'd_build_global_bends d_build_tight_global d_build_compare '
                    'd_build_not_length_335 d_build_not_extent_235',
    'BuildSample': 'd_bank_floor d_build_floor d_proposals_bound d_retry_search d_build_search '
                   'd_build_score d_build_global',
}


def check_root(module, proofs):
    source = ROOT/'FormLang'/f'Diagram{module}.form'
    result = subprocess.run([ROOT/'form', '--check', source], cwd=ROOT, env={'PATH': ''},
                            text=True, capture_output=True, timeout=300)
    if result.returncode or result.stderr:
        raise SystemExit(f'{source.name}: exit {result.returncode}: {result.stderr}')
    checked = set(result.stdout.splitlines())
    for line in checked:
        if ' axioms:' in line:
            raise SystemExit(f'{source.name}: {line}')
    for name in proofs.split():
        if f'checked {name} by term' not in checked:
            raise SystemExit(f'{source.name}: missing proof {name}')
    # The independent drawings are challenges, never renderer inputs or
    # dependencies of the proof about the actual Build winner.
    if module in ('Verified', 'BuildSample'):
        for rival in ('dBuildTight', 'dBuildClean'):
            if f'checked {rival} by term' in checked:
                raise SystemExit(f'{source.name}: unexpected import of {rival}')
    print(f'PASS: {source.name}: {proofs}', flush=True)


def main():
    digest = sha256((ROOT/'form').read_bytes()).hexdigest()
    if (ROOT/'bootstrap/form.sha256').read_bytes() != f'{digest}  form\n'.encode():
        raise SystemExit('form does not match bootstrap/form.sha256')
    print(f'form: {digest}', flush=True)
    for module, proofs in PROOFS.items():
        check_root(module, proofs)
    for script in ('test-diagram-svg.py', 'test-diagram-mutations.py'):
        subprocess.run([sys.executable, '-Bu', ROOT/'scripts'/script], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
