#!/usr/bin/env python3
"""Check Form ports of non-Architecture Lean leaves (Hardware, Machine,
Experiments) and kill one implementation mutant per gate, using the same
runner as check-architecture.py."""
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    'check_architecture', Path(__file__).resolve().parent / 'check-architecture.py')
arch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(arch)

GATES = [
    ('FramePilot',
     ['fp_movsb_spec', 'fp_shape_certified', 'fp_count_certified',
      'fp_execute_certified', 'fp_linked_copy_pt', 'fp_ex_copy'],
     # Read from the destination instead of the source.
     '(r (add s k)) (r a)', '(r (add d k)) (r a)', 'fp_movsb_spec'),
    ('HwIntegerControl',
     ['add64', 'taken', 'nextRip', 'branch_targets', 'add64_below', 'ex_carry_val',
      'ex_carry_flags', 'ex_overflow_val', 'ex_overflow_flags', 'ex_less', 'ex_small_flags'],
     # OF forgets that the result sign must differ from the operand sign.
     '(andB (beqB (sign x) (sign y)) (bne (sign (lowK icN64 (nadd x y))) (sign x)))',
     '(beqB (sign x) (sign y))',
     'ex_small_flags'),
    ('MachPrefixWindow',
     ['count', 'stride', 'Window', 'exactCount', 'positive', 'Move', 'advance', 'spLimit', 'Walk',
      'walkInvariant', 'walkPositive', 'pgLimit', 'Accepted', 'acceptedRange', 'boundary', 'endPage',
      'boundaryFacts', 'clamp', 'Check', 'checkInvariant', 'discardPositive', 'ex_walk0'],
     # A fresh level-4 table gets a zero stack-probe limit instead of 2048.
     'pick Nat (beq level four) n2048 n4096',
     'pick Nat (beq level four) zero n4096',
     'sp_cases'),
    ('ArchSynthesis',
     ['ExactCost', 'straight', 'compiled', 'frontier', 'mem_frontier', 'implementation', 'Covers',
      'undominated', 'optimal_of_bound', 'ex_frontier'],
     # Design 0 ties design 1, so both stay on the frontier.
     '(mk two zero zero zero zero) (mk one',
     '(mk one zero zero zero zero) (mk one',
     'ex_frontier'),
    ('ArchGrammar',
     ['mix_checked', 'mix_exact', 'learn', 'generate', 'mem_generate', 'generate_complete_pt', 'discover',
      'mem_discover', 'discover_complete_pt', 'ex_learn', 'ex_discover'],
     # The second example picks a new design for action 1.
     'pick Nat (beq a zero) two two',
     'pick Nat (beq a zero) two one',
     'ex_learn'),
    ('ArchPrune',
     ['exhaustive', 'skip', 'prune', 'subset', 'retained_or_beaten', 'equivalent', 'prune_exact', 'ex_prune'],
     # The tying branch gets a floor the seed strictly beats, so it is skipped.
     '(mk one zero zero zero zero) (consL Nat three',
     '(mk two zero zero zero zero) (consL Nat three',
     'ex_prune'),
    ('ArchLookup',
     ['ready', 'preserve', 'code', 'straight_code', 'correct', 'checked', 'exact', 'tradeoff', 'restricted',
      'ex_none', 'ex_empty', 'ex_emit', 'covers', 'pareto', 'arithmetic_price', 'lower', 'optimal'],
     # The recomputation adds r0 instead of doubling r1, computing 3x.
     '(sbasic (iadd one one one))',
     '(sbasic (iadd one one zero))',
     'correct'),
    ('ArchWorkload',
     ['EnabledWorkload', 'totalPrice', 'workloadCode', 'eval_workload', 'compiled_workload',
      'workloadFrontier', 'mem_workloadFrontier_iff', 'ex_total', 'ex_wfront'],
     # Design 0 also pays two instructions per action, so design 1 dominates it.
     '(mk zero one zero zero zero)',
     '(mk two one zero zero zero)',
     'ex_wfront'),
    ('ArchSearch',
     ['search', 'search_exact', 'selected', 'minimum_le', 'estimate_le', 'branches_lower', 'exhaustive_eq',
      'erase_head', 'mem_exhaustive_head', 'solve', 'solve_exact', 'solve_compiled', 'ex_pruned', 'ex_solve'],
     # Design 2 now costs 5, so the seed no longer beats the floor-3 branch.
     '(pick Nat (beq i one) three one)',
     '(pick Nat (beq i one) three five)',
     'ex_pruned'),
    ('HwDma',
     ['isolated', 'ex_store', 'ex_frame', 'ex_isolated'],
     # The frame example reads RAM word 1 instead of 3.
     'Eq N (ram1 three) nz',
     'Eq N (ram1 one) nz',
     'ex_frame'),
    ('NatRootMark',
     ['snapshot_code', 'snapshot_cost', 'snapshot_spec', 'ex_mark', 'ex_root', 'ex_keep'],
     # The mark stores r16 instead of r17.
     '(sbasic (st rmN16 rmN17))',
     '(sbasic (st rmN16 rmN16))',
     'snapshot_spec'),
    ('NatKCarve',
     ['no_overflow', 'committed_pres', 'committed_succ', 'carve_fit', 'carve_miss', 'carve_zero', 'carve_isa', 'ex_carve'],
     # The success path writes the start address to the flag word.
     '(sbasic (st three kcN18))',
     '(sbasic (st four kcN18))',
     'carve_fit'),
    ('HwServiceIrq',
     ['irq_pending_of_bypass', 'irq_ticks_mono', 'irq_progress', 'irq_count_bound', 'irq_tick_index', 'irq_bound',
      'irq_repeat_step', 'irq_starvation', 'irq_fair_witness', 'ex_starve', 'ex_fair', 'ex_ticks'],
     # A delivery adds zero ticks and a non-delivery adds one.
     'add r (pick Nat (siHit (tevent t n) v) one zero)',
     'add r (pick Nat (siHit (tevent t n) v) zero one)',
     'ticks_le_add'),
    ('NatKReady',
     ['kr_covers', 'kr_probe_spec', 'kr_scan_spec', 'kr_schedule_spec', 'kr_selection', 'kr_no_ready',
      'kr_isolated', 'kr_register_frame', 'kr_sample_hit', 'kr_sample_idle', 'kr_sample_self',
      'kr_sample_first', 'ex_kr_select'],
     # Setup loads the wrong next-pointer offset.
     '    (sbasic (li krR18 three))) (sbasic (li krR19 one))) (sbasic (li krR20 zero)))',
     '    (sbasic (li krR18 two))) (sbasic (li krR19 one))) (sbasic (li krR20 zero)))',
     'kr_schedule_spec'),
    ('NatMod',
     ['nmod_beq_no', 'nmod_of_lt', 'nmod_lt', 'nmod_idem', 'nmod_succ_mod', 'nmod_shift', 'nmod_self',
      'nmod_add_self', 'nmod_lt_succ_cases', 'nmod_add_mod_self', 'nmod_reg'],
     # The regression claims 10 % 3 = 2.
     'Holds (beq (natMod (add seven three) three) one)',
     'Holds (beq (natMod (add seven three) three) two)',
     'nmod_reg'),
    ('ArchBootDispatch',
     ['bd_retire', 'dpreserve', 'bd_evaluate', 'dchecked', 'dexact', 'bd_unique', 'selected_forward', 'bd_dominates',
      'selected_eval', 'dispatch_exact', 'dispatch_isa', 'ex_price'],
     # The pool lists reload twice instead of offering forward.
     'consL DPlan dreload (consL DPlan dforward (nilL DPlan))',
     'consL DPlan dreload (consL DPlan dreload (nilL DPlan))',
     'bd_unique'),
    ('ArchServicePilotTlbKeep',
     ['xmiss_other', 'xlate_other', 'xlate_hit', 'look_other', 'step_cr3', 'step_keep', 'run_keep', 'urun_keep',
      'user_sup_any', 'ex_addr', 'ex_urun'],
     # The first instruction is a data move, so the user run does not stop.
     '(xcons (imovCr3 nz) (xcons (ild nz nz) xnil))',
     '(xcons (imov nz one) (xcons (ild nz nz) xnil))',
     'ex_urun'),
    ('ArchCounterexample',
     ['cx_found', 'cx_missed', 'cx_depth_sound', 'cx_depth_complete', 'cx_complete', 'cx_sound', 'cx_shortest',
      'cx_found_race', 'cx_replay_race', 'cx_too_shallow', 'cx_atomic_control', 'cx_bad_start'],
     # The race trace ends with the right thread still loaded, so search finds a different trace.
     '(cxMk one cxDone cxDone)) (nilL CxE)',
     '(cxMk one cxDone (cxLoaded zero))) (nilL CxE)',
     'cx_found_race'),
    ('ArchServicePlatformInstallPorts',
     ['ipStep', 'ipRun', 'ip_lofree', 'ip_chunk', 'ip_step_proj', 'ip_trace', 'ip_unique', 'ip_execute', 'ip_exact',
      'ip_ex_out', 'ip_ex_movdx', 'ip_ex_empty', 'ip_ex_trunc', 'ip_ex_bad'],
     # The boot bytes are claimed to take 35 instructions instead of 36.
     'def ipN36 : Nat := val (n0 (n0 (n1 (n0 (n0 (n1 nz))))))',
     'def ipN36 : Nat := val (n1 (n1 (n0 (n0 (n0 (n1 nz))))))',
     'ip_execute'),
    ('ArchBootCarve',
     ['bc_preserve', 'bc_eager_fit', 'bc_eager_miss', 'bc_evaluate', 'bc_checked', 'bc_exact', 'bc_unique',
      'bc_selected_guarded', 'bc_comparison', 'bc_allocator_exact', 'bc_ex_price'],
     # The eager miss is claimed to retire 6 instructions instead of 7.
     'pick Cost fit hitCost (bcPlanRec (fun (x : BcPlan) => Cost) (mk seven two',
     'pick Cost fit hitCost (bcPlanRec (fun (x : BcPlan) => Cost) (mk six two',
     'bc_eager_miss'),
    ('NatSysKernel',
     ['sk_alloc_spec', 'sk_alloc_isolated',
      'sk_alloc_in_bounds', 'sk_yield_frame', 'sk_yield_spec', 'sk_yield_ring', 'sk_yieldN_ring', 'sk_yield_fair', 'sk_ex_wrap', 'sk_ex_cost'],
     # yield follows the hp field (offset 2) instead of next (offset 3).
     '(sbasic (li skN18 three)))',
     '(sbasic (li skN18 two)))',
     'sk_yield_frame'),
    ('ArchScheduler',
     ['sch_preserves', 'sch_other_at', 'sch_other', 'sch_straight', 'sch_correct', 'sch_checked', 'sch_exact', 'sch_fair',
      'sch_baseline_price', 'sch_arithmetic_price', 'sch_frontier', 'sch_optimal', 'sch_ex_other'],
     # The address sum is claimed to be 131 instead of 64 + 68.
     'def sc132 : Nat := add (mul ten (add ten three)) two',
     'def sc132 : Nat := add (mul ten (add ten three)) one',
     'sch_other_at'),
    ('ArchDispatch',
     ['dp_act_dec', 'dp_preserve', 'dp_linear', 'dp_correct', 'dp_checked', 'dp_exact', 'dp_ex_skip', 'dp_ex_noskip',
      'dp_ex_discover', 'dp_ex_restricted', 'dp_results_one', 'dp_choice', 'dp_synthesized', 'dp_novel', 'dp_optimal',
      'dp_enabled', 'dp_fair_ticks', 'dp_run', 'dp_baseline_cost', 'dp_ex_price'],
     # The winner's workload is claimed to cost 15 instructions instead of 14.
     'def dpRunCost : Cost := mk (add ten four) three two zero zero',
     'def dpRunCost : Cost := mk (add ten five) three two zero zero',
     'dp_run'),
    ('SysCore',
     ['sys_correct', 'sys_straight', 'sy_ex_code', 'sy_ex_cost', 'sy_ex_loop'],
     # copy is claimed to use li 1 as its zero instead of li 0.
     'def syCopy : SyExp -> Sys SyExp := fun (e : SyExp) => syBind SyExp SyExp (syImm zero)',
     'def syCopy : SyExp -> Sys SyExp := fun (e : SyExp) => syBind SyExp SyExp (syImm one)',
     'sy_ex_code'),
    ('LevEncoding',
     ['me_tri', 'me_case_meNeg1', 'me_case_meZ0', 'me_case_meP1', 'me_transition', 'me_reverse_bit', 'me_ex_cell', 'me_ex_horizontal'],
     # The horizontal -1 encoding is claimed to be (yes, no) instead of (yes, yes).
     '(pair Bit Bit yes yes) := eq_refl (pair Bit Bit yes yes)',
     '(pair Bit Bit yes no) := eq_refl (pair Bit Bit yes no)',
     'me_ex_horizontal'),
    ('ArchServicePilotPorts',
     ['spp_exact_bytes', 'spp_trace', 'spp_ex_run'],
     # The shipped bytes are claimed to produce no trace.
     'eq_refl (runSome (tappend uart (tappend pit pic)))',
     'eq_refl runNone',
     'spp_ex_run'),
    ('S2TermOpenAlgebra',
     ['toaSpine', 'NeutralAlgebra', 'toa_appK', 'toa_ex_spine'],
     # The spine of 3 over [1, 2] is claimed to be 5.
     '(consL Nat two (nilL Nat)))) six := eq_refl six',
     '(consL Nat two (nilL Nat)))) five := eq_refl five',
     'toa_ex_spine'),
    ('S2TermOpenAlgebraOrder',
     ['cover_head', 'cover_join', 'spineLE_nil', 'spineLE_cons', 'too_prime', 'too_spine_le', 'too_ex_spine', 'too_ex_join'],
     # The spine of 1 over [2] is claimed to be 4.
     '(consL Nat two (nilL Nat))) three := eq_refl three',
     '(consL Nat two (nilL Nat))) four := eq_refl four',
     'too_ex_join'),
    ('NatKReadyProgressOrder',
     ['kpRange', 'kpRoute', 'kpOrder', 'kpMaskFlag', 'kpMaskOrder', 'kp_ex_range', 'kp_ex_flag', 'kp_ex_order'],
     # The order is claimed to start at 0 instead of the successor 2.
     '(consL Nat two (consL Nat zero (nilL Nat))) :=\n  eq_refl (consL Nat two (consL Nat zero (nilL Nat)))',
     '(consL Nat zero (consL Nat two (nilL Nat))) :=\n  eq_refl (consL Nat zero (consL Nat two (nilL Nat)))',
     'kp_ex_order'),
    ('ExpSysVDisp8',
     ['svStep', 'svDecodeF', 'svDecode', 'svBytes', 'sv_decoded'],
     # The second load is claimed to target register 7 instead of 6.
     'svP zero zero (svP six eight',
     'svP zero zero (svP seven eight',
     'sv_decoded'),
    ('NatAsm',
     ['as_twice_correct', 'as_ex_block'],
     # The block's first op is claimed to load 6 instead of 7.
     'icons (asLi one seven) (icons (asSt zero one)',
     'icons (asLi one six) (icons (asSt zero one)',
     'as_ex_block'),
    ('SysLayout',
     ['ly_offsetL_le', 'ly_offset_size_le', 'ly_ex_offset', 'ly_ex_size', 'ly_ex_field', 'ly_ex_free'],
     # Field 1 is claimed to take 4 words instead of 3.
     '(pair Nat Nat one three)',
     '(pair Nat Nat one four)',
     'ly_ex_offset'),
    ('S2TermUniverseBase',
     ['tubProd', 'tubRest', 'SeparatedAlgebra', 'tub_appK', 'tub_ex_prod'],
     # The product of 2 and 3 with code 1 is claimed to be 5.
     'two three) six := eq_refl six',
     'two three) five := eq_refl five',
     'tub_ex_prod'),
    ('S2TermUniverseOrder',
     ['tuoBit', 'tuoOrderFields', 'tuoBridgeFields', 'OrderedAlgebra', 'tuo_toSeparated', 'tuo_ex_bit_yes', 'tuo_ex_bit_no'],
     # Bit no is claimed to give top (7) instead of bot.
     'three seven no) three := eq_refl three',
     'three seven no) seven := eq_refl seven',
     'tuo_ex_bit_no'),
    ('VectorSumRace',
     ['vrStep', 'vrHorizontal', 'vr_rot', 'vrHorizontalStep', 'vrHorizontalFold', 'vrVectorSum', 'vr_wadd_assoc', 'vr_pow2_pos', 'vr_vector_sum_u64', 'vr_ex_sum'],
     # The wrapped sum of [5, 6, 7] mod 8 is claimed to be 3.
     '(nilL Nat)))))) two := eq_refl two', '(nilL Nat)))))) three := eq_refl three',
     'vr_ex_sum'),
    ('S2TermModelAlgebra',
     ['tmMax', 'tmSort', 'TmProductLaw', 'TmModel', 'TmHolds', 'tm_product', 'tm_mem_prod', 'tm_holds_specialize', 'tm_ex_sort0', 'tm_ex_sort'],
     # The sort of (2, 3) is claimed to be 2 instead of max 3.
     '(tmSort two three) three := eq_refl three', '(tmSort two three) two := eq_refl two',
     'tm_ex_sort'),
    ('ExpTimingError',
     ['TContains', 'te_ordered_of_separated', 'teRow', 'teCheckBounds', 'te_checkBounds_iff', 'te_ordered_of_checked', 'te_ex_ok', 'te_ex_bad'],
     # The out-of-bounds row (2 above [-1, 1]) is claimed to pass the check.
     '(ofNat one) (ofNat two)) (nilL TSample))) no := eq_refl no', '(ofNat one) (ofNat two)) (nilL TSample))) yes := eq_refl yes',
     'te_ex_bad'),
    ('ExpSafeReorderWitness',
     ['srStore', 'sr_pick_swap', 'sr_distinct_stores_commute_pt', 'sr_same_address_distinguishes', 'sr_store_other', 'sr_intermediate_loads', 'sr_ex_same'],
     # The later same-address store is claimed to lose (load 1, not 2).
     'srM zero one) zero two zero) two := eq_refl two', 'srM zero one) zero two zero) one := eq_refl one',
     'sr_ex_same'),
    ('ExpRustClosure',
     ['RcReach', 'rc_start', 'rc_next', 'rc_finite_execution_safe', 'rc_checked_execution_safe', 'rc_bad', 'rc_claim', 'rc_missing_edge_unsound', 'rc_ex_checked'],
     # The unsafe exit (no to yes) is claimed to be a checked edge.
     'rc_ex_checked : Eq Bit (rcCheckedB no yes) no := eq_refl no', 'rc_ex_checked : Eq Bit (rcCheckedB no yes) yes := eq_refl yes',
     'rc_ex_checked'),
    ('ExpMatrixWidth',
     ['mw_take_append_drop', 'mw_length_drop', 'mw_ceil_le', 'mw_lower', 'mw_fill_spec', 'mw_tight', 'mw_ceil32', 'mw_width32', 'mw_width33', 'mw_ex_fill'],
     # The second slot of fill 2 2 [1, 2, 3] is claimed to hold two positions.
     'mwL) one))) one := eq_refl one', 'mwL) one))) two := eq_refl two',
     'mw_ex_fill'),
    ('HwRegisterFile',
     ['rfPut', 'rf_put_same', 'rf_put_other', 'rf_write32_parts', 'rf_write16_parts', 'rf_write8_parts', 'rf_high_word', 'rf_writeHigh8_parts', 'rf_paddq_low', 'rf_vpaddq128_low', 'rf_upper_difference', 'rf_vpaddq256_lanes', 'rf_ex_put'],
     # Writing register 2 is claimed to clobber register 3 with the written value.
     'two five three) three := eq_refl three', 'two five three) five := eq_refl five',
     'rf_ex_put'),
    ('NatMinMax',
     ['natMax', 'le_max_l', 'le_max_r', 'max_le', 'max_eq_r', 'max_eq_l', 'nmin_eq_l', 'le_min', 'min3_eq', 'min_swap', 'nsub_succ_l', 'nsub_pert_c', 'nsub_pert_a', 'min_succ', 'max_succ', 'mm_ex'],
     # max 2 3 is claimed to be 2.
     'def natMax : Nat -> Nat -> Nat := fun (a b : Nat) => pick Nat (leb a b) b a', 'def natMax : Nat -> Nat -> Nat := fun (a b : Nat) => pick Nat (leb a b) a b',
     'le_max_l'),
    ('LevUnary',
     ['luDist', 'lu_step1', 'lu_step0', 'lu_unary', 'lu_cell_symm', 'lu_symmetric', 'lu_length_lb', 'LuSub', 'lu_sub_up', 'lu_subsequence', 'lu_ex_dist'],
     # distance [1, 2] [2] is claimed to be 2.
     '(consL Nat two (nilL Nat))) one := eq_refl one', '(consL Nat two (nilL Nat))) two := eq_refl two',
     'lu_ex_dist'),
    ('Utf8Spec',
     ['UtfValid', 'UtfScan', 'utf_scan_tr', 'utf_clean_fwd', 'utf_clean_bwd', 'utf_three_fwd', 'utf_three_bwd', 'utf_four_fwd', 'utf_four_bwd', 'utf_sound', 'utf_complete', 'utf_local_iff_valid', 'utf_ex_two', 'utf_ex_num'],
     # [194, 194] is claimed valid: the second byte is no continuation.
     'consL Nat ue128 (nilL Nat))) :=', 'consL Nat ue194 (nilL Nat))) :=',
     'utf_ex_two'),
    ('TenancyCores',
     ['tcStep', 'tcObs', 'TcNI', 'tc_sim', 'tc_pinned_colored_ni', 'tc_gang_ni', 'tc_shared_llc_leaks', 'tc_core_sharing_leaks', 'tc_ex_key', 'tc_ex_mod'],
     # The shared-LLC trace is claimed to cost 3 misses, as if the LLC were not shared.
     'tcTr tcS0)) four := eq_refl four', 'tcTr tcS0)) three := eq_refl three',
     'tc_ex_key'),
    ('TenancyMixed',
     ['mxStepA', 'mxHobs', 'MxInv', 'mx_inv_step', 'mx_inv_stepS', 'mx_mixed_unaware_linux', 'mx_naive_deferral_breaks', 'mx_aware_only_no_shootdown', 'mx_ex_naive', 'mx_ex_lazy'],
     # The lazy kernel never performs the pending shootdown before an unaware write.
     'let c := andB lazy (andB (notB a) (mxPend Th s));', 'let c := andB lazy (andB (notB a) no);',
     'mx_inv_step'),
    ('TenancyConc',
     ['qcStep', 'qcRnd', 'qcObs', 'QcNI', 'qc_inv_step', 'qc_other_step', 'qc_own_step', 'qc_round_ni', 'qc_tdma_ni', 'qc_contention_leaks', 'qc_coherence_leaks', 'qc_ex_cont', 'qc_ex_coh'],
     # Every access updates the caches, ignoring line ownership.
     '(orB (e (own (snd Bit Nat x)) u) (sh (snd Bit Nat x)))\n', '(orB (e (own (snd Bit Nat x)) u) yes)\n',
     'qc_inv_step'),
    ('RamReplayFacts',
     ['stopInd', 'RfFin', 'finish_none', 'execute_none', 'RfRem', 'remember_none', 'param_fail_zero', 'rf_ex_slot3', 'rfAdr', 'RfMiss', 'RfHit', 'RfMisA', 'rf_mis_agree', 'rf_mis_miss', 'RfRes', 'RfScan', 'rf_scan', 'rf_nmin80', 'rf_required_g', 'rf_required', 'rf_lookup', 'rf_execute_hit', 'rf_execute_short', 'RfFRes', 'RfFresh', 'rf_fresh', 'rf_fresh_required', 'rf_execute_full', 'rf_successor_pool', 'rf_adr_eq', 'rf_cursor_ne', 'RfWords', 'rf_bridge_miss', 'rf_bridge_hit', 'rf_bridge_cursor', 'rf_intern_fresh', 'rf_realize_snoc', 'rf_exec_fresh', 'rf_post_fresh', 'rf_fresh_bit', 'rf_step_fresh'],
     # A refused parameter call claims to publish a nonzero cache entry.
     '(ran : Eq RmOut (rmParameter T C B Cap L K m i f) (rmout r nnone)) : Eq Nat (r (add K (rmPIdx i))) zero :=', '(ran : Eq RmOut (rmParameter T C B Cap L K m i f) (rmout r nnone)) : Eq Nat (r (add K (rmPIdx i))) one :=',
     'param_fail_zero'),
    ('ByteRaise',
     ['raiseB', 'raise', 'bcompile', 'lowB_raiseB', 'lower_raise', 'bcompile_correct', 'ex_raise', 'ex_bcompile'],
     # The byte store gets scale 1 at width 64, which raiseB must reject.
     '(bstr w64 eight zero one)',
     '(bstr w64 one zero one)',
     'ex_raise'),
    ('X64SysN',
     ['gsrun_straight', 'gsrun_while', 'x64_run_loop', 'ex_straight'],
     # The straight instance is claimed to retire three x86 instructions instead of two.
     'def exStrN : Nat := two',
     'def exStrN : Nat := three',
     'ex_straight'),
    ('X64SysB',
     ['Fit2', 'bx64_correct', 'ex_bx64_raise', 'ex_bx64'],
     # The bx64 example's byte store gets scale 1 at width 64, which raise must reject.
     'def exBxP : BStmt := bsseq (bsbasic (bli zero two)) (bsbasic (bstr w64 eight zero one))',
     'def exBxP : BStmt := bsseq (bsbasic (bli zero two)) (bsbasic (bstr w64 one zero one))',
     'ex_bx64_raise'),
    ('X64AbiW',
     ['ffr_xset_gp', 'ffr_pu_gp', 'ex_ffr'],
     # The frame example claims the GP write reads back at RSP.
     # Frame-memory mutants (tPu t0 -> t0) are not used: they only fail on checker budget, not type mismatch.
     'def ffrReg : N := GP',
     'def ffrReg : N := RSP',
     'ex_ffr'),
    ('X64ScrubX',
     ['x86_prefix', 'access', 'at_ret', 'sc_closed', 'sc_step', 'sc_fetch'],
     # The PC 7 store writes the counter register instead of zero, so the fetch dispatch must reject.
     '  (xlcons (xtest sR11) (xlcons (xjz (ofNat sc10)) (xlcons (xleaS sR14 GP sR3) (xlcons (xst sR14 sR10) (xlcons (xlea sR3 sR3 sR0)',
     '  (xlcons (xtest sR11) (xlcons (xjz (ofNat sc10)) (xlcons (xleaS sR14 GP sR3) (xlcons (xst sR14 sR11) (xlcons (xlea sR3 sR3 sR0)',
     'sc_fetch'),
    ('X64Scrub',
     ['safe_run', 'native_lowers', 'wrapped', 'native_1024', 'ks_gscrub', 'sc_cnt2', 'xupd_coh', 'xupd_mcoh'],
     # The per-iteration x86 count claim (11) is wrong, so the loop-length equation must reject.
     'def scU11 : Nat := add eight three',
     'def scU11 : Nat := add eight four',
     'sc_y'),
    ('NatKServiceRecovery',
     ['sr_malformed', 'sr_refused', 'sr_admission', 'sr_deny', 'sr_refuse_session', 'sr_debited', 'sr_j_admission',
      'sr_j_cancelled', 'sr_j_executed', 'sr_j_ledger', 'sr_offline', 'sr_recovered', 'sr_quarantined',
      'sr_stale_restore', 'sr_finish_spec', 'sr_finish_pair', 'sr_protocol', 'sr_ex_offline', 'sr_ex_protocol',
      'sr_cap_kmax', 'sr_ex_protocol_kmax', 'sr_cap_iscap'],
     # A restart is allowed to change the next-anchor endpoint.
     '(fun (s t : RState) => And (Eq Account (old t) (old s)) (Eq Account (nxt t) (nxt s))) Truth',
     '(fun (s t : RState) => And (Eq Account (old t) (old s)) Truth) Truth',
     'sr_offline'),
    ('NatKAccess',
     ['ka_checked', 'ka_propagate', 'ka_gcov', 'guest_prefix', 'ka_ex_fetch', 'ka_ex_guest', 'ka_guest_prefix_min'],
     # The post-load pointer slack moves off the pc after the load.
     '(add (sregs s one) (kaSl (beq m ka8)))',
     '(add (sregs s one) (kaSl (beq m ka9)))',
     'ka_g7'),
    ('BitVec',
     ['bv_map2_tb', 'bv_ext', 'bv_trunc_mod', 'bv_tb_val', 'bv_not_val', 'bv_decide', 'bv_demorgan',
      'bv_shr_val', 'bv_shr_tb', 'bv_extract_val', 'bv_extract_tb', 'bv_shl_val', 'bv_tw_hi', 'bv_tw_lo',
      'bv_concat_val', 'bv_concat_tb', 'bv_extract_concat_lo', 'bv_extract_concat_hi', 'bv_inst_not',
      'bv_add_comm', 'bv_add_assoc', 'bv_add_zero', 'bv_add_neg', 'bv_sub_add_neg', 'bv_add_sub_cancel', 'bv_sub_self',
      'bn_map2_val', 'bv64_not', 'bv64_and', 'bv64_lit'],
     # Bitwise not must flip the bit.
     'def bvNotB : Bit -> Bit := fun (a : Bit) => pick Bit a no yes',
     'def bvNotB : Bit -> Bit := fun (a : Bit) => pick Bit a yes yes',
     'bv_beq_sound'),
    ('Utf8Lookup',
     ['bn_shr_val', 'bn_trunc_val', 'u_fetch_val', 'u_flags_val', 'u_lex', 'u_lexeq', 'u_pair_nib', 'u_flags_nib',
      'u_all_sound', 'u_table', 'flags_eq_pairRules'],
     # The surrogate rule (lead 0xed, continuation >= 0xa0) reports bit 3.
     '(pick Nat (andB eED gA0) eight',
     '(pick Nat (andB eED gA0) four',
     'u_table'),
    ('HwBinary64',
     ['bkSign', 'bkExp', 'bkFrac', 'bkClassify', 'bkFinite', 'nonfinite_iff', 'bkFlip', 'flip_sign',
      'flip_exponent', 'flip_fraction', 'flip_twice', 'flip_class', 'flip_finite', 'bn_zero_test',
      'bk_ex_zero', 'bk_ex_one', 'bk_neg1074', 'bk_ex_normal', 'bk_ex_special'],
     # The exponent bias is off by one (1074 instead of 1075).
     'zsub (ofNat e) (ofNat bk1075)',
     'zsub (ofNat e) (ofNat bk1074)',
     'bk_neg1074'),
    ('MyersJoint',
     ['mj_h1_dec', 'mj_h1', 'mj_h2_dec', 'mj_h2', 'horizontal_n', 'horizontal', 'mj_ex'],
     # The factored mv mask drops the eq term from ~(pv | eq).
     'fun (b0 b1 b2 b3 : Bit) => bvBeq (bvOrB b0 (bvNotB (bvOrB b1 (bvOrB (bvXorB b2 b1) b3)))) (bvOrB b0 (bvAndB (bvNotB b2) (bvNotB (bvOrB b1 b3))))',
     'fun (b0 b1 b2 b3 : Bit) => bvBeq (bvOrB b0 (bvNotB (bvOrB b1 (bvOrB (bvXorB b2 b1) b3)))) (bvOrB b0 (bvAndB (bvNotB b2) (bvNotB b1)))',
     'mj_h1_dec'),
    ('MyersCascade',
     ['bv_sum_tb', 'bv_add_tb', 'bv_car_succ', 'mc_b_tb', 'mc_car_tb', 'shifted_carry_n', 'shifted_carry',
      'xor_mask_n', 'xor_mask', 'final_n', 'final16', 'final32', 'final64', 'mc_ex_shift', 'mc_ex_final'],
     # The carry-out mask forgets to complement the sum.
     'bvOr n (mcU n P E) (bvAnd n (bvNot n (mcS n P E)) P)\n',
     'bvOr n (mcU n P E) (bvAnd n (mcS n P E) P)\n',
     'mc_b_tb'),
    ('MyersOpt',
     ['moGate', 'moInput', 'moSpec', 'mo_tab', 'mo_gate_val', 'mo_input_val', 'mo_same', 'mo_cell', 'no_two',
      'mo_wit_x', 'mo_wit_n', 'witnesses', 'mo_ex'],
     # Opcode 3 becomes OR-NOT, which would allow a two-gate solution.
     '(pick Nat (beq op two) (bvXor n x y) (bvAnd n (bvNot n x) y)))',
     '(pick Nat (beq op two) (bvXor n x y) (bvOr n (bvNot n x) y)))',
     'mo_gate_val'),
    ('RamReplayFresh',
     ['rfr_lift_arm', 'rfr_lift_base', 'rfr_lift_pick', 'rfr_sig', 'rfr_word0', 'rfr_cancel', 'rfr_inj', 'rfrDN', 'rfrAt', 'rfr_at_def0', 'rfr_at_def92', 'rfr_at_def93', 'rfr_at_def212', 'rfr_chk_sound', 'rfr_chk', 'rfr_ok', 'rfr_enc_dec', 'rfr_dk_lt', 'rfr_at_ne', 'rfr_tab_ne_lift'],
     # The last replay group's constant is off by one, so the fixed table at index 212 must reject.
     '(natSub g rfr62) rfr31))', '(natSub g rfr62) rfr30))',
     'rfr_at_def212'),
    ('RamReplayOff79',
     ['r79L', 'r79R', 'r79', 'r79_val', 'r79_lt', 'r79_L', 'r79_R', 'r79_arm_L', 'r79_arm_R', 'r79_below', 'r79_same', 'r79_diff', 'r79_ne'],
     # The right table joins the wrong parameter, so its offset-79 word must reject.
     '(klTJoin kjimax (klTParam kp3) (klTParam kp0))', '(klTJoin kjimax (klTParam kp2) (klTParam kp0))',
     'r79_R'),
    ('MyersEncoding',
     ['me_packed', 'me_vertical_packed', 'me_xor0', 'me_invariant', 'me_x3g', 'me_maj', 'me_dbl0', 'me_dbls', 'me_tb_zero', 'me_cb', 'me_b0', 'me_bs', 'MeInjB', 'me_inject', 'meW64', 'meW32', 'me_inject64', 'me_inject32', 'me_inject16', 'me_inject_ex', 'meN3', 'meV3', 'meN12', 'meV12', 'meN48', 'meV48', 'meN60', 'meV60', 'meN51', 'meV51', 'meN15', 'meV15', 'meN42', 'meV42', 'meN63', 'meV63', 'meN7', 'meV7', 'meN56', 'meV56', 'meN24', 'meV24', 'meN39', 'meV39', 'meN32', 'meV32', 'meN31', 'meV31', 'me_l2', 'meNotN', 'me_lnot', 'meGateN', 'me_gate_val', 'meInput', 'meInputN', 'me_input_val', 'meTarget', 'meTgtN', 'me_orL', 'me_orR', 'me_tgt_holds', 'meNfP', 'me_nf_tab', 'me_not_free', 'meA', 'meB', 'meBN', 'meCell', 'meTabP', 'me_tab_use', 'me_hb', 'MeRest', 'me_case', 'me_tab32', 'meAN', 'meACell', 'me_atab', 'me_a_use', 'me_a_val', 'me_no_two', 'me_witnesses'],
     # Opcode 3 uses OR instead of AND-NOT.
     '  pick N (beq op zero) (bnMap2 bvAndB w x y) (pick N (beq op one) (bnMap2 bvOrB w x y) (pick N (beq op two) (bnMap2 bvXorB w x y) (bnMap2 bvAndB w (meNotN w x) y)))',
     '  pick N (beq op zero) (bnMap2 bvAndB w x y) (pick N (beq op one) (bnMap2 bvOrB w x y) (pick N (beq op two) (bnMap2 bvXorB w x y) (bnMap2 bvOrB w (meNotN w x) y)))',
     'me_gate_val'),
    ('MyersCover',
     ['mcvNine', 'mcv_l2', 'mcvN15', 'mcvV15', 'mcvN240', 'mcvV240', 'mcvN30', 'mcvV30', 'mcvN480', 'mcvV480', 'mcvN511', 'mcvV511', 'mcvNear', 'mcvLhs', 'mcvCovers', 'mcvComplete', 'mcv_tbN', 'mcvSelN', 'mcv_sel_val', 'mcvNearN', 'mcv_near_val', 'mcvShlN', 'mcv_shl_val', 'mcvLhsN', 'mcv_lhs_val', 'mcv_cov', 'mcv_triangular', 'mcv_capacity', 'mcv_capacity_ex'],
     # The near selector returns t instead of p.
     '(pick Nat (bvTB t i) p zero)', '(pick Nat (bvTB t i) t zero)',
     'mcv_near_val'),
    ('MyersFused',
     ['mfL', 'mfA', 'mfS', 'mfR', 'mf_ok_hi', 'mf_shl0', 'mf_shlS', 'mf_pow2_add', 'mf_cat_ok', 'mf_clo', 'mf_chi', 'mf_or_no', 'mf_s_ok', 'mf_hand_lo', 'mf_hand_cases', 'mf_hand_hi', 'mf_handoff', 'mfK63', 'mf_handoff64', 'mf_handoff_ex', 'mf_alt_bit', 'mf_alternative', 'mfW256', 'mf_alternative256', 'mfP', 'mfRange', 'mfNine', 'mfEdge', 'mfEdges', 'mfNodup', 'mfPeq', 'mfElem', 'mfNodupB', 'mf_beq_refl', 'mf_peq_refl', 'mf_elem_mem', 'mf_pick_split', 'mf_nodup_sound', 'mfValid', 'mf_coverage', 'mf_within_line', 'mf_lin_p', 'mf_lin_q', 'mf_lin4', 'mf_endpoints', 'mf_endpoints_ex', 'mfFoldl', 'mf_foldl_append', 'mf_resume'],
     # The handoff low part shifts hi instead of lo.
     'def mfA : Nat -> Nat -> Nat -> Nat := fun (k hi lo : Nat) => bvOr (succ k) (bvShl (succ k) one hi) (bvShr k lo)',
     'def mfA : Nat -> Nat -> Nat -> Nat := fun (k hi lo : Nat) => bvOr (succ k) (bvShl (succ k) one hi) (bvShr k hi)',
     'mf_hand_hi'),
    ('MyersSimd',
     ['msSBin', 'msBand', 'msBor', 'msBxor', 'msAndNot', 'msPlus', 'msSOp', 'msOnes', 'msMov', 'msBin', 'msShr', 'msLookup', 'msReadCarry', 'msWriteCarry', 'msAdvance', 'msOutput', 'msSLoop', 'msMkLoop', 'msSt', 'msNine', 'msTen', 'ms13', 'ms14', 'ms15', 'ms63', 'msPutOp', 'msSRun', 'msSId', 'msSTemp', 'msSBuild', 'msSAssign', 'msSysStep', 'msSysLoop', 'msAsmStep', 'msAsmLoop', 'ms_same_step', 'ms_same_vector_code'],
     # The first step uses OR instead of AND.
     '(msBin msBand five two p)', '(msBin msBor five two p)',
     'ms_same_step'),
    ('X64ResetBytes',
     ['reset_encoded', 'reset_encodeAll', 'reset_decoded', 'rb_at', 'rbe1', 'rbe3', 'rbe2', 'rb_dec', 'rbr1', 'rbr3', 'rbr2', 'rbr4', 'rbr5', 'rb_assoc', 'RDJ', 'RGJ', 'SpecP', 'rsp_nil', 'rsp_tl', 'rsp_body', 'rsp_fin', 'rsp_cons', 'rsp_all', 'linked_decode', 'reset_branches'],
     # The encoder equation claims an extra leading byte; resetBytes lives in X64ResetBytesData.
     '(brok resetBytes) := eq_refl (brok resetBytes)',
     '(brok (bscons nz resetBytes)) := eq_refl (brok (bscons nz resetBytes))',
     'reset_encoded'),
    ('RamReplayLoop',
     ['rf_ready_append', 'rf_ready_fill', 'RfExecRes', 'rf_exec_step', 'rf_fill_fits', 'rf_prep_step', 'rf_succ_no', 'rf_succ_step', 'rfpList', 'rf_list_len', 'RfGet', 'rf_list_get', 'rf_list_mem', 'rf_list_fresh', 'rf_list_fresh_lift', 'rfMissMem', 'RfMissRes', 'rf_miss_step', 'rf_room', 'rf_fuel_le', 'rf_fuel', 'rf_src', 'RfWB', 'rf_succ_list', 'RfSlots', 'rf_keep_af', 'rf_slots_trans', 'rf_lt_pred', 'rfSuccMem', 'rfA', 'RfTail', 'rf_tail', 'rmBind', 'rfStage1', 'RfHeadM', 'RfHead', 'rf_slot_ne', 'rf_addr_nz', 'rf_head_zero', 'rfJoinT', 'rfJoinMem', 'rf_head_succ', 'rfS', 'rfImp', 'rfD0', 'rfK0', 'rfD1', 'rfK1', 'rfD2', 'rfK2', 'rfX4', 'rfX3', 'rfX2', 'rfX1', 'rfDec', 'rfSlotOk', 'rfPB', 'rfP2', 'rfP1', 'rfPOk', 'rfAL', 'rfLeS', 'rfY2', 'rfY1', 'rfY0', 'rfAtomOk', 'rf71', 'rfAChk', 'RfAChkS', 'rf_achk_sound', 'rf_achk', 'rf_atom_ok', 'rf_beq', 'rf_imp', 'rf_ok_dec', 'rf_ok_y0', 'rf_ok_slot', 'rf_ok_y1', 'rf_ok_p', 'rf_ok_y2', 'rf_ok_les', 'rf_ok_ht', 'rf_ok_pj', 'rf_dec_x1', 'rf_dec_x2', 'rf_dec_x3', 'rf_dec_x4', 'rf_at_dec', 'rf_at0', 'rf_at1', 'rf_at2', 'rf_l1', 'rf_l2', 'rf_eq_r', 'RfSl', 'RfLInv', 'rf_sl_v', 'rf_sl_z', 'rf_pick_v', 'rf_inv_rd', 'rf_inv_sl', 'rf_head_n', 'rf_ht0', 'rf_head_any', 'rfK2f', 'rfK1f', 'rfAtomO', 'rfM3', 'RfAtomR', 'RfTrip', 'rf_hm_rest', 'rf_hm_rd', 'RfT1', 'RfT2', 'RfT3', 'RfT4', 'rf_tl1', 'rf_tl2', 'rf_tl34', 'rf_tl3', 'rf_tl4', 'rf_atom_of', 'rf_atom', 'rfRunK', 'rfRun', 'RfRunM', 'RfRunS', 'rf_run'],
     # A 72nd atom does not fit in the 213 slots.
     'def rf71 : Nat := succ rfr70', 'def rf71 : Nat := succ (succ rfr70)',
     'rf_achk'),
    ('RamReplayLoopEnd',
     ['rfr211', 'rfIn', 'rf_end_eq', 'rf_end_c4', 'rf_end_src', 'RfRP', 'rf_lift211', 'rf_lt211', 'rf_in_tmp', 'rf_in_rep', 'rf_in_miss', 'rf_in_hit', 'rf_room212', 'rf_end_372', 'rf_end_hit', 'rf_end_371', 'rf_end_cursor', 'rf_end_cache', 'rfLm', 'rf_lift212', 'RfWL', 'rf_lm_tmp', 'rf_lm_rep', 'rf_len_ge', 'rf_end_293', 'RfEnd9914', 'rf_end_9914', 'RfE6', 'RfE5', 'RfE4', 'RfE3', 'RfE2', 'RfEFacts', 'rf_lt0_71', 'rf_le71', 'rf_end_facts', 'RfEndM', 'rf_end', 'rf_end_slot3'],
     # The wrong lift address must break rf_lift211.
     'def rfr211 : Nat := add (mul rfr70 three) one', 'def rfr211 : Nat := add (mul rfr70 three) two',
     'rf_lift211'),
    ('KResetCheck',
     ['krcP', 'krc16392', 'krcK', 'krc42', 'krc37', 'krc8184', 'krc8192', 'krc8193', 'krc48', 'krc16344', 'krcHi', 'krcSP', 'krcReg', 'krcMem', 'krcT', 'krcB', 'krc_lt', 'krc_pick', 'krc_t1', 'krc_t2', 'krc_t3', 'krc_t4', 'krc_rg', 'krc_xr', 'krc_regs', 'krc_mm', 'krc_mem', 'krc_coh', 'krc_sup', 'krc_v8', 'krc_e1', 'krc_g', 'krc_adr', 'krc_xsp', 'krc_sp', 'krc_lo', 'krc_48', 'krc_8k', 'krc_l2', 'krc_gap', 'krc_nf', 'krc_hi', 'krc_win', 'krc_kk', 'krc_top', 'krc_ar', 'krc_base', 'krc_r7', 'krc_r7v', 'krc_entry', 'krc1023', 'krc_no', 'krc_out', 'krc_a0', 'krc_a1', 'krc_a2', 'krc_i0', 'krc_i1', 'KrcGoal', 'krc_rm', 'krc_example'],
     # 1023 becomes 1022.
     'def krc1023 : N := (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 nz))))))))))', 'def krc1023 : N := (n0 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 (n1 nz))))))))))',
     'krc_a1'),
    ('KResetMap',
     ['kr_lowers', 'KrExec', 'kr_execute', 'kr_srun_inv', 'kr_take_run', 'kr_simulate_prefix'],
     # Dropping the RET must break the lowering.
     'theorem kr_lowers : Eq XLR (lowerA scCode (x1 xret))', 'theorem kr_lowers : Eq XLR (lowerA scCode xlnil)',
     'kr_lowers'),
    ('RamReplayMissQ',
     ['rqU', 'rqFd', 'rqD', 'rqOk', 'rqChk', 'RqChkS', 'rq_chk_sound', 'rq_chk', 'rq_not_beq', 'rq_slot_lt', 'rq_slot_diff', 'rq_slot_ne', 'rq_fresh', 'rqSmall', 'RqSmallS', 'rq_small_sound', 'rq_small', 'rq_w1', 'rq_wu', 'rqM', 'rq_rep', 'rq_noroom', 'rq_intern', 'rq_execute', 'RqEnd9914', 'rq_end_9914', 'RqEndM', 'rq_end'],
     # The param-0 table is in the pool, so the scan must hit.
     'def rqU : Table := klTParam kp3', 'def rqU : Table := klTParam kp0',
     'rq_chk'),
    ('KAdmissionEmit',
     ['val_inc', 'val_bin', 'val_pl', 'ev_val', 'map_val', 'kaimg_g', 'kaimg_t', 'v_tt', 'kval_pow2N', 'v_add', 'v_mul', 'v_rk', 'v_m1', 'v_rec', 'v_row', 'v_pick', 'v_slot', 'v_peer', 'mapU_cong', 'kaEmit_sound'],
     # One emitted word is changed.
     'def kaWes0_0 : WEL := (wcons (wk kaC0) (wcons (wk kaC17) (wcons (wk kaC60)', 'def kaWes0_0 : WEL := (wcons (wk kaC0) (wcons (wk kaC17) (wcons (wk kaC17)',
     'kaimg_g'),
    ('KAdmissionSafe',
     ['kaReject','kaTransition_homed','kaArena_bounds','ka_committed','kaMachine_safe'],
     # The arena size is changed from 720960 to 720961.
     'def kaArenaN : N := (n0 (n0 (n0 (n0 (n0 (n0 (n1', 'def kaArenaN : N := (n1 (n0 (n0 (n0 (n0 (n0 (n1',
     'kaArena_bounds'),
    ('X64Guest',
     ['guest_safe','guest_srun','guest_safe64','guest_srun64','xg_cov','xg_lift'],
     # One access-table site is changed.
     'kaP (beq m ka4) (Eq Nat (sregs s five) zero)', 'kaP (beq m ka5) (Eq Nat (sregs s five) zero)',
     'xg_3'),
    ('X64Placement',
     ['patch_offsets','stack'],
     # The 0x8000 constant becomes 0x8001.
     'def kb8000 : N := (n0 (n0', 'def kb8000 : N := (n1 (n0',
     'patch_offsets'),
    ('KProcessEmit',
     ['kpC0', 'kpC1', 'kpC2', 'kpC3', 'kpC4', 'kpC5', 'kpC6', 'kpC7', 'kpC8', 'kpC9', 'kpC10', 'kpC11', 'kpC12', 'kpC13', 'kpC14', 'kpC15', 'kpC16', 'kpC17', 'kpC18', 'kpC19', 'kpC20', 'kpC21', 'kpC22', 'kpC23', 'kpC24', 'kpC25', 'kpC26', 'kpC27', 'kpC28', 'kpC29', 'kpC30', 'kpC31', 'kpC32', 'kpC33', 'kpC34', 'kpC35', 'kpC36', 'kpC37', 'kpC38', 'kpC39', 'kpC40', 'kpC41', 'kpC42', 'kpC43', 'kpC44', 'kpC45', 'kpC46', 'kpC47', 'kpC48', 'kpC49', 'kpC50', 'kpC51', 'kpC52', 'kpC53', 'kpC54', 'kpC55', 'kpC56', 'kpC57', 'kpC58', 'kpC59', 'kpC60', 'kpC61', 'kpC62', 'kpC63', 'kpC64', 'kpC65', 'kpC66', 'kpC67', 'kpC68', 'kpC69', 'kpC70', 'kpC71', 'kpC72', 'kpC73', 'kpC74', 'kpC75', 'kpC76', 'kpC77', 'kpC78', 'kpC79', 'kpC80', 'kpC81', 'kpC82', 'kpC83', 'kpC84', 'kpC85', 'kpC86', 'kpC87', 'kpC88', 'kpC89', 'kpC90', 'kpC91', 'kpC92', 'kpC93', 'kpC94', 'kpC95', 'kpC96', 'kpC97', 'kpC98', 'kpC99', 'kpC100', 'kpC101', 'kpC102', 'kpC103', 'kpC104', 'kpC105', 'kpC106', 'kpC107', 'kpC108', 'kpC109', 'kpC110', 'kpC111', 'kpC112', 'kpC113', 'kpC114', 'kpC115', 'kpC116', 'kpC117', 'kpC118', 'kpC119', 'kpC120', 'kpC121', 'kpC122', 'kpC123', 'kpC124', 'kpC125', 'kpC126', 'kpC127', 'kpC128', 'kpC129', 'kpC130', 'kpC131', 'kpC132', 'kpC133', 'kpC134', 'kpC135', 'kpC136', 'kpC137', 'kpC138', 'kpC139', 'kpC140', 'kpC141', 'kpC142', 'kpC143', 'kpC144', 'kpC145', 'kpC146', 'kpC147', 'kpC148', 'kpC149', 'kpC150', 'kpC151', 'kpC152', 'kpC153', 'kpC154', 'kpC155', 'kpC156', 'kpC157', 'kpC158', 'kpC159', 'kpC160', 'kpC161', 'kpC162', 'kpC163', 'kpC164', 'kpC165', 'kpC166', 'kpC167', 'kpC168', 'kpWes0_5', 'kpWes0_4', 'kpWes0_3', 'kpWes0_2', 'kpWes0_1', 'kpWes0_0', 'kpWes1_14', 'kpWes1_13', 'kpWes1_12', 'kpWes1_11', 'kpWes1_10', 'kpWes1_9', 'kpWes1_8', 'kpWes1_7', 'kpWes1_6', 'kpWes1_5', 'kpWes1_4', 'kpWes1_3', 'kpWes1_2', 'kpWes1_1', 'kpWes1_0', 'kpWes2_5', 'kpWes2_4', 'kpWes2_3', 'kpWes2_2', 'kpWes2_1', 'kpWes2_0', 'kpWes3_6', 'kpWes3_5', 'kpWes3_4', 'kpWes3_3', 'kpWes3_2', 'kpWes3_1', 'kpWes3_0', 'kpWes4_0', 'kpWes', 'kpGen', 'kpU', 'kpimg_g', 'kpimg_e', 'kpM1N', 'kpBoundN', 'kp_v_m1', 'kp_v_bound', 'kpZ', 'kpImgB', 'kpImgE', 'kpEmit_sound', 'kpEmit_ready'],
     # One emitted word is changed.
     'def kpWes0_0 : WEL := (wcons (wk kpC0) (wcons (wk kpC16) (wcons (wk kpC85)', 'def kpWes0_0 : WEL := (wcons (wk kpC0) (wcons (wk kpC16) (wcons (wk kpC16)',
     'kpimg_g'),
    ('KCloneEmit',
     ['kce18', 'kceC0', 'kceC1', 'kceC2', 'kceC3', 'kceC4', 'kceC5', 'kceC6', 'kceC7', 'kceC8', 'kceC9', 'kceC10', 'kceC11', 'kceC12', 'kceC13', 'kceC14', 'kceC15', 'kceC16', 'kceC17', 'kceC18', 'kceC19', 'kceC20', 'kceC21', 'kceC22', 'kceC23', 'kceC24', 'kceC25', 'kceC26', 'kceC27', 'kceC28', 'kceC29', 'kceC30', 'kceC31', 'kceC32', 'kceW_clone_7', 'kceW_clone_6', 'kceW_clone_5', 'kceW_clone_4', 'kceW_clone_3', 'kceW_clone_2', 'kceW_clone_1', 'kceW_clone_0', 'kce_img_clone', 'kceBin_clonearena', 'kce_sound_clonearena'],
     # The first emitted word is changed.
     'def kceW_clone_0 : WEL := (wcons (wk kceC0)', 'def kceW_clone_0 : WEL := (wcons (wk kceC1)',
     'kce_img_clone'),
    ('KStoreEmit',
     ['kseC0', 'kseC1', 'kseC2', 'kseC3', 'kseC4', 'kseC5', 'kseC6', 'kseC7', 'kseC8', 'kseC9', 'kseC10', 'kseC11', 'kseC12', 'kseC13', 'kseC14', 'kseC15', 'kseC16', 'kseC17', 'kseC18', 'kseC19', 'kseC20', 'kseW_w_3', 'kseW_w_2', 'kseW_w_1', 'kseW_w_0', 'kse_img_w', 'kseW_r_2', 'kseW_r_1', 'kseW_r_0', 'kse_img_r', 'kseBin_storeparent', 'kse_sound_storeparent', 'kseBin_storechild', 'kse_sound_storechild'],
     # The first emitted word is changed.
     'def kseW_w_0 : WEL := (wcons (wk kseC0)', 'def kseW_w_0 : WEL := (wcons (wk kseC1)',
     'kse_img_w'),
    ('KPacketEmit',
     ['kpeS8', 'kpeSO', 'kpeSF', 'kpeDO', 'kpeDF', 'kpe_vb', 'kpe_vsb', 'kpe_vdb', 'kpeC0', 'kpeC1', 'kpeC2', 'kpeC3', 'kpeC4', 'kpeC5', 'kpeC6', 'kpeC7', 'kpeC8', 'kpeC9', 'kpeC10', 'kpeC11', 'kpeC12', 'kpeC13', 'kpeC14', 'kpeC15', 'kpeC16', 'kpeC17', 'kpeC18', 'kpeC19', 'kpeC20', 'kpeC21', 'kpeW_t_4', 'kpeW_t_3', 'kpeW_t_2', 'kpeW_t_1', 'kpeW_t_0', 'kpe_img_t', 'kpeBin_sendchild', 'kpe_sound_sendchild'],
     # The first emitted word is changed.
     'def kpeW_t_0 : WEL := (wcons (wk kpeC0)', 'def kpeW_t_0 : WEL := (wcons (wk kpeC1)',
     'kpe_img_t'),
    ('KOwnedMapEmit',
     ['kmeC0', 'kmeC1', 'kmeC2', 'kmeC3', 'kmeC4', 'kmeC5', 'kmeC6', 'kmeC7', 'kmeC8', 'kmeC9', 'kmeC10', 'kmeC11', 'kmeC12', 'kmeC13', 'kmeC14', 'kmeC15', 'kmeC16', 'kmeC17', 'kmeC18', 'kmeC19', 'kmeC20', 'kmeC21', 'kmeC22', 'kmeC23', 'kmeC24', 'kmeC25', 'kmeC26', 'kmeC27', 'kmeC28', 'kmeC29', 'kmeC30', 'kmeC31', 'kmeC32', 'kmeC33', 'kmeC34', 'kmeC35', 'kmeC36', 'kmeC37', 'kmeC38', 'kmeC39', 'kmeC40', 'kmeC41', 'kmeC42', 'kmeC43', 'kmeC44', 'kmeC45', 'kmeC46', 'kmeC47', 'kmeW_p_10', 'kmeW_p_9', 'kmeW_p_8', 'kmeW_p_7', 'kmeW_p_6', 'kmeW_p_5', 'kmeW_p_4', 'kmeW_p_3', 'kmeW_p_2', 'kmeW_p_1', 'kmeW_p_0', 'kme_img_p', 'kmeW_d_10', 'kmeW_d_9', 'kmeW_d_8', 'kmeW_d_7', 'kmeW_d_6', 'kmeW_d_5', 'kmeW_d_4', 'kmeW_d_3', 'kmeW_d_2', 'kmeW_d_1', 'kmeW_d_0', 'kme_img_d', 'kmeBin_frameparent', 'kme_sound_frameparent', 'kmeBin_framechild', 'kme_sound_framechild', 'kmeBin_framedrop', 'kme_sound_framedrop'],
     # The first emitted word is changed.
     'def kmeW_p_0 : WEL := (wcons (wk kmeC0)', 'def kmeW_p_0 : WEL := (wcons (wk kmeC1)',
     'kme_img_p'),
    ('ArchConcurrent',
     ['cc_Safe', 'cc_Init', 'cc_Enabled', 'cc_prog', 'cc_Step', 'cc_Compatible', 'cc_next', 'cc_initial', 'cc_preserve', 'cc_link', 'cc_obs', 'cc_obs_safe', 'cc_observer_trace', 'cc_hit0', 'cc_hit_le', 'cc_lt_le', 'cc_hit_step', 'cc_hit', 'leadsTo_stutter', 'cc_skip_link'],
     # The instance next relation is replaced by a constant one.
     'cc_link Unit MSt Nat (fun (i : Unit) (s : MSt) => Truth) (fun (i : Unit) (s : MSt) (a : Nat) => Truth) (fun (i : Unit) => skipNext)', 'cc_link Unit MSt Nat (fun (i : Unit) (s : MSt) => Truth) (fun (i : Unit) (s : MSt) (a : Nat) => Truth) (fun (i : Unit) (s : MSt) (a : Nat) (t : MSt) (c : Cost) => Eq MSt s zst)',
     'cc_skip_link'),
    ('ArchKernelLeaf',
     ['kl_inl', 'kl_inr', 'kl_resetPre', 'kl_resetPost', 'kl_reset_total', 'kl_invokePre', 'kl_invoke_total', 'kl_dispatchPost', 'kl_dispatch_total', 'kl_readyPre', 'kl_readyPost', 'kl_ready_total', 'kl_carvePost', 'kl_carve_pick', 'kl_carve_total', 'kl_reset_zst'],
     # The carve cost is changed from hit to miss.
     '(Eq Cost c hitCost)', '(Eq Cost c missCost)',
     'kl_carve_total'),
    ('X64GuestLoad',
     ['lt_le_lt', 'gl_bound', 'guest_loaded', 'guest_refines', 'gR8_val', 'gR9_val', 'gl_r8', 'gl_r9', 'gr_r89', 'guest_refines_r89'],
     # Register 8 is changed to 9.
     'def gR8 : N := (n0 (n0 (n0 (n1 nz))))', 'def gR8 : N := (n1 (n0 (n0 (n1 nz))))',
     'gR8_val'),
    ('ArchPairedProc',
     ['pp_roles', 'pp_m0', 'pp_ms', 'pp_complete', 'pp_Nodup', 'pp_nodupB', 'pp_andl', 'pp_andr', 'pp_neq', 'pp_notmem', 'pp_nodup_sound', 'pp_nodup_offsets', 'pp_unique', 'pp_tenant', 'pp_source', 'pp_requires', 'pp_ensures', 'pp_safe', 'pp_enabled', 'pp_next', 'pp_prog', 'pp_initial', 'pp_preserve', 'pp_lift', 'pp_implements', 'pp_code', 'pp_contract', 'pp_reset_zst'],
     # One role is listed twice (rreset replaced by rdispatch); gates ArchPairedRole via its importer.
     'consL Role rdispatch (consL Role rinvoke (consL Role rreset (consL Role (raccount no kdispatch) (consL Role (raccount yes kdispatch)\n', 'consL Role rdispatch (consL Role rinvoke (consL Role rdispatch (consL Role (raccount no kdispatch) (consL Role (raccount yes kdispatch)\n',
     'pp_complete'),
    ('ArchBootPair',
     ['bpS13', 'bpS09', 'bpR', 'bp_slotN', 'bp_tokenN', 'bp_slot', 'bp_token', 'bp_result', 'bp_token_lit', 'bp_token_slot', 'bp_result_word', 'bp_nne', 'bp_distinct', 'bp_outside', 'bp_token_ne', 'bp_resume', 'bp_abi', 'bp_Live', 'bp_init', 'bp_safe', 'bp_enabled', 'bp_price', 'bp_Frame', 'bp_next', 'bp_view', 'bp_rely', 'bp_prog', 'bp_inl', 'bp_inr', 'bp_initial', 'bp_preserve', 'bp_upd_same', 'bp_upd_other', 'bp_ne_sym', 'BpFp', 'bp_fp', 'bp_fp_rw', 'bp_post', 'bp_impl', 'bp_stable', 'bp_other', 'bp_dec', 'bpSafe', 'bpInit', 'bpEnabled', 'bpStep', 'bpNext', 'bpProg', 'bp_n2', 'bp_n3', 'bp_n4', 'bp_n1', 'bp_refine', 'bp_compatible', 'bp_linked', 'bp_cpreserve', 'bp_cinitial', 'lc_init', 'lc_safe', 'lc_enabled', 'lc_next', 'lc_initial', 'lc_preserve', 'bp_oview', 'bp_label', 'bp_tenant_initial', 'bp_sim_same', 'BpSim', 'bp_sim_eq', 'bp_sim_case_same', 'bp_sim_case_diff', 'bp_tenant_simulate', 'BpStepH', 'bp_nr_core', 'bp_nr_step', 'BpNR', 'bp_nr_ind', 'bp_no_resurrection', 'BpDec', 'bp_allj', 'bp_pick', 'bp_decide', 'bp_decision', 'bp_mem0', 'bp_s0', 'bp_two', 'bp_s0_yes', 'bp_s0_no', 'bp_s0_init', 'bp_s0_safe'],
     # A distinctness witness compares a state with itself.
     'bp_nne bpS13 bpR decide', 'bp_nne bpS13 bpS13 decide',
     'bp_outside'),
    ('ArchPairedImage',
     ['pi_one', 'pi_ones', 'pi_init_of', 'pi_initialized', 'pi_linked', 'pi_accept_pages', 'pi_accept_pair', 'pi_dispatch_site', 'pi_interrupt_site', 'pi_site_ends', 'pi_match_inst', 'pi_initialization', 'pi_confinement', 'pi_pin_token_yes', 'pi_pin_token_no', 'pi_pin_jobcr3', 'pi_pin_roots', 'pi_pin_page'],
     # Mutant at pi_dispatch_site.
     'def pi_blocks : List Block := pi_fixed', 'def pi_blocks : List Block := nilL Block',
     'pi_dispatch_site'),
    ('ArchLoaderCoh',
     ['ValKeyed', 'ld_mem', 'ld_keyed', 'ld_coh', 'ld_mem_coh', 'ld_inst', 'ld_inst_keyed', 'ld_le', 'ld_pa0', 'ld_place', 'ld_place_coh', 'BootLoaded', 'boot_coh', 'BootImage', 'boot_image_coh', 'boot_image_inst'],
     # The loaded memory is keyed by the wrong function.
     'h) (ld_keyed img)', 'h) (ld_keyed ofU)',
     'ld_mem_coh'),
    ('ArchPairedGen',
     ['pg_accept_base', 'pg_linked', 'pg_dispatch_linked', 'pg_invoke_linked', 'pg_reset_linked', 'pg_acc0_linked', 'pg_match', 'pg_inA', 'pg_dispatch_match', 'pg_invoke_match', 'pg_reset_match', 'pg_acc_mem', 'pg_acc_match', 'pg_dispatch_site', 'pg_linked_all', 'pg_reset_size', 'pg_reset_off', 'pg_dispatch_off'],
     # Mutant at pg_dispatch_off.
     'theorem pg_dispatch_off : Eq Nat (pp_offset rdispatch) (val ppx1640)', 'theorem pg_dispatch_off : Eq Nat (pp_offset rdispatch) (val ppx1cb0)',
     'pg_dispatch_off'),
    ('X64Receipt',
     ['roundtrip', 'read_field', 'read_line', 'emit_eq', 'rc_gen', 'interrupt_eq', 'exit_line', 'paired', 'terminal'],
     # A receipt digit constant is off by one.
     'def rn87 : N := (n1 (n1 (n1 (n0 (n1 (n0 (n1 nz)))))))', 'def rn87 : N := (n0 (n1 (n1 (n0 (n1 (n0 (n1 nz)))))))',
     'digit_eq_n'),
    ('X64ResetJ',
     ['t_awb', 't_away'],
     # A tenant stack literal loses its top bit.
     '(n1 (n1 (n1 (n1 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 (n1 nz)))))))))))))', '(n1 (n1 (n1 (n1 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 nz))))))))))))',
     't_awb'),
    ('X64ResetRange',
     ['cnt_eq'],
     # The reset word count is off by one.
     'def c19 : Nat := add (add six five) (add two six)', 'def c19 : Nat := add (add six five) (add two five)',
     'cnt_eq'),
    ('X64InvokeBytes',
     ['invoke_bytes', 'en83', 'ivY_eq'],
     # One invoke chunk's first byte is changed.
     'def ivB83 : Bytes := (bscons (n1 (n1 (n0', 'def ivB83 : Bytes := (bscons (n0 (n1 (n0',
     'en83'),
    ('X64ReceiptImage',
     ['decoded', 'checked_interrupt', 'jobs', 'returns', 'linked_eq', 'checked_pair'],
     # One fixed-slot byte of the smov encoding is changed.
     '(bc (rb rx4 rx8) (bc (rb rx8 rxb) (bc (rb rx4 rx3) (bc (rb rx2 rx0) bn))))', '(bc (rb rx4 rx8) (bc (rb rx8 rxb) (bc (rb rx4 rx4) (bc (rb rx2 rx0) bn))))',
     'fixed_decode'),
    ('ArchResetLinked',
     ['rl_setA', 'rl_pick_no', 'rl_lvl', 'rl_lvl2', 'rl_l1', 'rl_l2', 'rl_ck', 'rl_iff4', 'rl_acc', 'rl_chk', 'rl_inst', 'rl_linked'],
     # The reset size premise is replaced by the reset offset.
     '      pg_reset_size (@and_intro', '      pg_reset_off (@and_intro',
     'rl_linked'),
    ('KBootQuotaLinked',
     ['kq_brInd', 'kq_of', 'kq_acc1', 'kq_linked_acc', 'kq_linked_reset', 'kq_inst'],
     # The zero offset witness is changed to one.
     'h (eq_refl zero) (KqLinked b off brerr)', 'h (eq_refl one) (KqLinked b off brerr)',
     'kq_of'),
    ('KBootQuotaRetire',
     ['kr_lt', 'kr_w', 'kr_ltw', 'kr_sd', 'kr_db', 'kr_ss', 'kbq_retire_real'],
     # The saved slot word loses its low bit.
     'def krS1 : N := (n1 ', 'def krS1 : N := (n0 ',
     'kr_ss'),
    ('X64ServiceWire',
     ['rt_byte', 'rt_bytes', 'sw_cp', 'wire', 'resumed'],
     # The byte bridge writes each byte doubled plus one.
     'bsCons (byteN b) r)', 'bsCons (n1 (byteN b)) r)',
     'rt_bytes'),
    ('KPacketEmit',
     ['kpe_vb', 'kpe_vsb', 'kpe_vdb', 'kpe_img_t', 'kpe_sound_sendchild'],
     # One emitted word takes the wrong constant.
     'def kpeW_t_4 : WEL := (wcons (wk kpeC7) ', 'def kpeW_t_4 : WEL := (wcons (wk kpeC8) ',
     'kpe_img_t'),
    ('KPartitionCases',
     ['kt_ne', 'kt_mk', 'kt_receipt', 'kt_wf_a', 'kt_len_a', 'kt_recv_a', 'kt_wf_b', 'kt_len_b', 'kt_recv_b', 'kt_wf_bad1', 'kt_len_bad1', 'kt_recv_bad1', 'kt_wf_bad2', 'kt_len_bad2', 'kt_recv_bad2', 'kt_wf_bad3', 'kt_len_bad3', 'kt_recv_bad3', 'kt_wf_bad4', 'kt_len_bad4', 'kt_recv_bad4', 'kt_wf_bad5', 'kt_len_bad5', 'kt_recv_bad5', 'kt_wf_bad6', 'kt_len_bad6', 'kt_recv_bad6', 'kt_wf_bad7', 'kt_len_bad7', 'kt_recv_bad7', 'kt_wf_bad8', 'kt_len_bad8', 'kt_recv_bad8', 'kt_wf_bad9', 'kt_len_bad9', 'kt_recv_bad9', 'kt_a_0', 'kt_a_1', 'kt_a_2', 'kt_a_lo', 'kt_a_hi'],
     # Tenant a call takes a changed argument.
     'def ktA : KCall := mkCall no yes zero six four two zero eight zero seven eight', 'def ktA : KCall := mkCall no yes zero six four two zero eight zero six eight',
     'kt_a_0'),
    ('TenancyOps',
     ['ts_cases', 'ts_yn', 'ts_pair', 'ts_cons', 'ts_pk', 'ag_mk', 'ag_m', 'ag_c', 'ts_ag_refl', 'ts_ag_trans', 'ownb_mk', 'ts_own', 'ts_own_v', 'ts_off', 'ts_obs_yes', 'ts_obs_no', 'ts_purge_yes', 'ts_purge_no', 'ts_key_yes', 'ts_key_no', 'ts_key', 'ts_fence_ni', 'ts_fence_price', 'ts_spec_leaks'],
     # The fence trace reads tenant memory instead of zero.
     'two)) (tsTr Tn s zero one))', 'two)) (tsTr Tn s (tsMem Tn s a) one))',
     'ts_own'),
    ('KSerialImage',
     ['ks_image', 'ks_emitted', 'ks_decoded_b', 'ks_decoded'],
     # One TX image byte 0xfd becomes 0xf8.
     '(bscons kybfd (bscons kyb03', '(bscons kybf8 (bscons kyb03',
     'ks_image'),
    ('KSerialRx',
     ['kr_generated', 'kr_image', 'kr_emitted', 'kr_decoded_b', 'kr_decoded'],
     # One RX mask byte is zeroed.
     'def krMaskB : Bytes := bscons krb25 (bscons krb9f ', 'def krMaskB : Bytes := bscons krb25 (bscons krb00 ',
     'kr_image'),
    ('KBufferProof',
     ['wp_intro', 'wp_basic', 'wp_skip', 'wp_seq', 'wp_take', 'kb_zero_of', 'kb_nz_of', 'wp_z', 'wp_nz', 'wp_if', 'kb_sub_le', 'kb_sub_leb', 'kb_op1', 'kb_lt_not', 'kb_tr', 'kb_sy', 'kb_le_bit', 'kb_op_bit', 'kb_lt_bit', 'kb_and_y', 'kb_and_n', 'kb_s1', 'kb_s2', 'kb_s3', 'kb_s123', 'kb_leaf_off', 'kb_leaf_big', 'kb_leaf_read', 'kb_rel4', 'kb_leaf_bad', 'kb_leaf_wbad', 'kb_leaf_write', 'kb_stmt', 'kbB0', 'kbB1', 'kbB2', 'kbB3', 'kbB4', 'kbB5', 'kbB6', 'kbB7', 'kbB8', 'kbB9', 'kb_refines_wp', 'kb_refines'],
     # The released row value becomes one.
     '(m (kbRow j)))) (kbRow j) zero', '(m (kbRow j)))) (kbRow j) one',
     'kbB1'),
    ('X64ResetLowBytes',
     ['rb_zero', 'rb_pos8', 'rb_dm', 'rb_ge', 'rb_lt', 'rb_cell_le', 'rb_cell_val', 'rb_b3', 'rb_b4', 'rb_lo', 'rb_hi', 'rb_idx', 'rb_ilt', 'rr_zero', 'rb_cleared', 'rb_e8F', 'rb_up', 'rb_dn', 'rb_nd_up', 'rb_nd_dn', 'rb_st_up', 'rb_st_dn', 'rb_pa', 'rb_pb', 'rb_pre', 'rb_peer', 'reset_bytes'],
     # The cell step goes down instead of up.
     '(rb_st_up ta tb q c hc b decide)', '(rb_st_dn ta tb q c hc b decide)',
     'rb_pa'),
    ('X64ResetExec',
     ['re_keep', 'reset_execute'],
     # The kept stack word is keyed by the first word.
     'Eq Nat (val c) (rstack j) -> Eq N (mmem (xm y) c) (mmem (xm x) c)', 'Eq Nat (val c) (rfirst j) -> Eq N (mmem (xm y) c) (mmem (xm x) c)',
     're_keep'),
    ('X64ResetAfter',
     ['af_a0_val', 'atb1', 'atb2', 'atb3', 'atb4', 'af_stable', 'af_t', 'af_c', 'af_p', 'af_in0', 'af_in1', 'af_in2', 'af_keep', 'af_mem', 'af_tc1', 'af_tc2', 'af_tc3', 'af_tc4', 'af_tables', 'af_look', 'active_after', 'ac_b1', 'ac_b2', 'ac_lo', 'ac_top', 'ac_hi', 'ac_priv', 'ac_hits', 'ac_slots', 'active_call'],
     # The private bound uses the wrong page.
     'Holds (xle (raHi j) (rwE8 (rwF j)))', 'Holds (xle (raP6 j) (rwE8 (rwF j)))',
     'ac_b1'),
    ('NatSyscall',
     ['sc_dispatch_code', 'sc_dispatch_split', 'sc_add_eq_zero', 'sc_sz_le', 'sc_chk_zero', 'sc_chk_bounds', 'sc_chk_iff', 'sc_pack', 'sc_post', 'sc_sl', 'sc_tz', 'sc_tnz', 'sc_rd', 'sc_upd', 'sc_te_yes', 'sc_te_no', 'sc_own_of', 'sc_not_own', 'sc_un', 'sc_case', 'sc_evA', 'sc_evB', 'sc_evS', 'sc_evC', 'sc_ld', 'sc_st', 'sc_call', 'sc_refines', 'sc_isa', 'sc_inst_own', 'sc_inst_hyp', 'sc_bb_refl', 'sc_bb_sound', 'sc_inst', 'sc_inst_val'],
     # The result register is off by one.
     'def scRES : Nat := sc16', 'def scRES : Nat := sc17',
     'sc_ld'),
    ('NatMmio',
     ['mm_il_app', 'mm_ny', 'mm_and_l', 'mm_and_r', 'mm_compile_straight', 'mm_putc_cost', 'mm_putc_code', 'mm_putc_trace', 'mm_putc_claim', 'mm_inst'],
     # The putc trace reads the wrong register.
     '(sregs s rs)', '(sregs s ra)',
     'mm_putc_trace'),
    ('NatTlb',
     ['tl_none_some', 'tl_some_inj', 'tl_bcases', 'tl_pick_y', 'tl_pick_n', 'tl_yn', 'tl_xlo_coh', 'tl_xl_coh', 'tl_agree_step', 'tl_coh_fillo', 'tl_coh_fill', 'tl_coh_store', 'tl_coh_step', 'tl_coh_fence', 'tl_pp_y', 'tl_pp_n', 'tl_pp_iy', 'tl_pp_in', 'tl_fok_nil', 'tl_fok_one', 'tl_fok_npt', 'tl_fence_tail', 'tl_fok_pt', 'tl_fs_move', 'tl_fs_back', 'tl_fs_coh', 'tl_fs_fence', 'tl_fs_all', 'tl_fenced_sound', 'tl_xlo_keep', 'tl_xl_keep', 'tl_keep_step', 'tl_persists', 'tl_run_append', 'tl_fence_necessary', 'tl_st0_coh', 'tl_stale_witness', 'tl_fenced_witness', 'tl_fenced_cost'],
     # The stale witness memory value changes.
     '(beq a tl100) seven', '(beq a tl100) six',
     'tl_stale_witness'),
    ('NatTrap',
     ['tr_ay', 'tr_save_straight', 'tr_restore_straight', 'tr_save_cost', 'tr_restore_cost', 'tr_and_yy', 'tr_and_xn', 'tr_and_nx', 'tr_lt_ne', 'tr_lt_le_ne', 'tr_inframe', 'tr_upd_cong', 'tr_pick_cong', 'tr_ss_mem_hit', 'tr_ss_mem_miss', 'tr_save_spec', 'tr_rs_hit', 'tr_rs_miss', 'tr_restore_spec', 'tr_save_frame', 'tr_restore_reg', 'tr_trap_roundtrip', 'tr_dbl4', 'tr_switch_cost', 'tr_switch_straight', 'tr_out_frame', 'tr_switch_spec', 'tr_switch_tlb_flushed', 'tr_trapEntry_cost', 'tr_trapExit_cost', 'tr_ctxSwitch_cost', 'tr_sys_switch', 'tr_example'],
     # Trap save stores every register to slot zero.
     '(st S i)', '(st S zero)',
     'tr_ss_mem_hit'),
    ('KBufferBytes',
     ['kb_hB', 'kb_packed', 'kb_not_yes', 'kb_spec3', 'kb_byte', 'kb_read_byte', 'kb_write_byte'],
     # The packed write stores v plus one.
     '    Eq Nat (kbWrite (wordView m) x v a) (wordView (upd m x v) a) :=', '    Eq Nat (kbWrite (wordView m) x v a) (wordView (upd m x (succ v)) a) :=',
     'kb_packed'),
    ('KBufferSafe',
     ['kbs_lit', 'ki_mk', 'ki_1', 'ki_2', 'ki_3', 'ki_4', 'ki_5', 'ki_6', 'ki_7', 'ki_8', 'kbs_sub', 'kbs_add', 'kbs_nz', 'kbs_lt', 'kbs_pick', 'kbs_nil', 'kbs_cons', 'kbs_checked', 'kbs_g0', 'kbs_g1', 'kbs_g2', 'kbs_g3', 'kbs_g4', 'kbs_g5', 'kbs_g6', 'kbs_g7', 'kbs_g8', 'kbs_g9', 'kbs_g10', 'kbs_g11', 'kbs_g12', 'kbs_g13', 'kbs_g14', 'kbs_g15', 'kbs_g16', 'kbs_g17', 'kbs_g18', 'kbs_g19', 'kbs_g20', 'kbs_g21', 'kbs_g22', 'kbs_g23', 'kbs_g24', 'kbs_g25', 'kbs_g26', 'kbs_g27', 'kbs_g28', 'kbs_g29', 'kbs_g30', 'kbs_g31', 'kbs_cov0', 'kbs_cov', 'kbs_prop', 'kbs_start', 'kbs_prefix_safe'],
     # The safe range is shifted by one.
     '(And (Lt i kb256) (Eq Nat a (add (kbBase j) i)))', '(And (Lt i kb256) (Eq Nat a (add (kbBase j) (succ i))))',
     'kbs_g16'),
    ('X64ReceiptWireImage',
     ['cw_ready', 'checked_wire'],
     # checked_wire readiness becomes vacuous.
     'Lt j n119 -> Holds (any RcByte thre (lsr j))) :\n', 'Lt j zero -> Holds (any RcByte thre (lsr j))) :\n',
     'checked_wire'),
    ('X64GuestMeter',
     ['meter_srun'],
     # The metered step count loses one.
     '(add seven (meter (kiIn q) (Req_code q))) :=', '(add six (meter (kiIn q) (Req_code q))) :=',
     'meter_srun'),
    ('KAdmissionLayout',
     ['ka_arena_le_max', 'ka_cur_lt', 'ka_rec_row', 'ka_row_slot', 'kaLayout', 'kaAllowed_bounds', 'ka_vs_zero', 'ka_vslot_empty', 'ka_sum_empty', 'kaValid_empty'],
     # The empty-slot proof uses the wrong side.
     '(@eq_symm Nat (m (add p one)) zero b)', '(@eq_symm Nat (m (add p one)) zero a)',
     'ka_vslot_empty'),
    ('KPagesService',
     ['ks_reject', 'ks_ex', 'ks_accept', 'filter_sound'],
     # Admission branches are swapped.
     'pick (Option (List Nat)) (ksAdmit xs) (kwOut xs) (none (List Nat))', 'pick (Option (List Nat)) (ksAdmit xs) (none (List Nat)) (kwOut xs)',
     'ks_reject'),
    ('NatPageTable',
     ['pg_xl_coh', 'pg_agree_step', 'pg_coh_fillo', 'pg_coh_fill', 'pg_tlb_step', 'pg_coh_step', 'pg_coh_fence', 'pg_safe_fence', 'pg_walk_regs', 'pg_upd_root', 'pg_safe_li', 'pg_safe_add', 'pg_safe_sub', 'pg_safe_ld', 'pg_st_l1', 'pg_safe_st', 'pg_fok_nil', 'pg_fok_one', 'pg_fence_tail', 'pg_fence_tail2', 'pg_fok_cons', 'pg_fs_move', 'pg_fs_back', 'pg_fs_coh', 'pg_fs_fence', 'pg_fs_all', 'pg_fenced_sound', 'pg_run_append', 'pg_run_cost_append', 'pg_runR_append', 'switchRoot_code', 'pg_16_15', 'pg_15_16', 'pg_sw_fok', 'pg_sw_root', 'switch_sound', 'pg_xl_keep', 'pg_keep_step', 'tlb_persists', 'pg_stale_load', 'switch_stale', 'st2_coh', 'pg_leak_t', 'pg_leak_r', 'pg_iso_t', 'pg_iso_r', 'leak_witness', 'isolated_witness', 'pg_17_15', 'pg_bl_fok', 'isolated_general', 'isolated_cost'],
     # A TLB miss costs one load.
     '(mk zero two zero zero zero) (fun (pa : Nat) => c0)', '(mk zero one zero zero zero) (fun (pa : Nat) => c0)',
     'isolated_cost'),
    ('KPipe',
     ['kp_send_code', 'kp_receive_code', 'kp_send_full', 'kp_se', 'kp_es', 'kp_beq_no', 'kp_upd_ne', 'kp_ne', 'kp_xy1', 'kp_le_of_no', 'kp_xy2', 'kp_cases', 'kp_advance', 'kp_wrap_z', 'kp_wrap_nz', 'kp_wrap', 'kp_lt_nz', 'kp_lt_z', 'kp_adv_z', 'kp_adv_nz', 'kp_nz_of_lt', 'kp_send_eval', 'kp_send_rest', 'kp_send_ok', 'kp_recv_eval', 'kp_recv_rest', 'kp_receive_ok', 'kp_receive_empty', 'kp_lt_ne', 'kp_lt2', 'kp_pos_spec', 'kp_bound', 'kp_cancel_r', 'kp_lap_abs', 'kp_uniq', 'kp_swap', 'kp_compose', 'kp_push', 'kp_shift', 'kp_hcancel', 'kp_distinct'],
     # Send adds the wrong register.
     '(pick Basic b (iadd kp16 kp16 kp23) (isub kp16 kp16 kp23))', '(pick Basic b (iadd kp16 kp16 kp16) (isub kp16 kp16 kp23))',
     'kp_send_ok'),
    ('KWake',
     ['kw_ran', 'kw_safe_intro', 'kw_mul_add', 'kw_m4', 'kw_cur_addr', 'kw_addr_b', 'kw_rec3', 'kw_kring_frame', 'kw_preserve', 'kw_rr', 'kw_rb', 'kw_one_nz', 'kw_cons_ne', 'kw_marked_same', 'kw_enqueue', 'kw_full', 'kw_block', 'kw_dequeue', 'kw_safe_cur', 'kw_asleep', 'kw_disp_hit', 'kw_disp_miss', 'kw_dispatch', 'kw_agrees', 'kw_some_eq', 'kw_step_put', 'kw_step_get', 'kw_step_pick', 'kw_invariant', 'kw_no_lost_wakeup', 'kw_sample_valid', 'kw_sample_separate', 'kw_initial_safe', 'kw_sample'],
     # Send stops marking the reader awake.
     'sseq kpSend (sifz three sskip (kwMark n rd one))', 'sseq kpSend (sifz three sskip (kwMark n rd zero))',
     'kw_enqueue'),
    ('NatKCapstone',
     ['kc_upd_lo', 'kc_lob', 'kc_lo', 'kc_keepA0', 'kc_keepA1', 'kc_keepS0', 'kc_keepS1', 'kc_keepC0', 'kc_keepC1', 'kd_pack', 'kd_ld', 'kd_st', 'kd_call', 'kd_exact', 'kcost_ld_ok', 'kcost_call_ok', 'kcost_call_bad', 'kc_bounds_cost', 'kl_le', 'kl_i', 'kl_r0', 'kl_r1', 'kl_fr', 'kc_fr', 'kc_tab_lt', 'kc_tab_out', 'kc_sc3', 'kc_s1m', 'kc_s1r', 'kc_s1', 'kc_s1t', 'kc_b_lo', 'kc_b3', 'kc_b4', 'kc_off', 'kcong_mk', 'kcb_mk', 'kc_congr', 'kc_pack', 'kc_hyp', 'kc_iff_tr', 'kc_rlo', 'kc_m4', 'kc_r4', 'kc_kw', 'kc_fin', 'kc_step', 'kr_nil', 'kr_sys', 'kr_kev', 'kc_app', 'kc_kev_inv', 'kc_kev_rel', 'kc_run_sys', 'run_obs', 'kernel_total', 'kobs_yes', 'kobs_no', 'kkey_cons', 'kkey', 'obsK_ni', 'kusers_pg', 'kernel_ni', 'ksnd_cons', 'obsK_snd', 'kernel_obs', 'kc_lt2', 'kc_lt3', 'kc_lay2', 'kc_own2_t', 'kernel_ni2'],
     # Ownership puts both tenants in one domain.
     '(leb (succ a) (mul three kH))) one two)', '(leb (succ a) (mul three kH))) one one)',
     'kc_lay2'),
    ('X64InvokeWrap',
     ['iv_tail', 'iv_rseq', 'iv_eseq', 'iv_rsp', 'iv_r0', 'iv_r2', 'iv_r2nm', 'iv_r2G', 'iv_frS', 'iv_mS', 'iv_fr', 'iv_mm', 'iv_o0', 'iv_o2', 'iv_wta', 'iv_conv', 'iv_wrapper'],
     # The wrapper result register changes.
     'Eq N (xr (execL ivResults tB) ivX2) (xr tB ivX9) :=', 'Eq N (xr (execL ivResults tB) ivX2) (xr tB ivX8) :=',
     'iv_r2'),
    ('X64AbiProj',
     ['pj_cong', 'pj_mod', 'pj_add8', 'pj_saved', 'pj_wm', 'pj_rsp', 'pj_sv', 'pj_slot', 'pj_df', 'pj_ret', 'pj_out', 'wrapper_sysv'],
     # rbx gets register number 2.
     'nz (n1 nz) (n0 (n1 nz)) (n1 (n1 nz))', 'nz (n1 nz) (n0 (n1 nz)) (n0 (n1 nz))',
     'pj_saved'),
    ('NatKCapstoneEv',
     ['kc_switch_mem', 'tick_straight', 'tick_cost', 'kc_below', 'kc_rec_lt', 'kc_cur_lt', 'kc_ne_sym', 'kc_tick_keep', 'tick_kev', 'kc_ne_off', 'kc_alloc_rec', 'alloc_kev', 'kc_not_in', 'freeze_kev', 'kc_alloc2', 'kc_tick2'],
     # The tick frame address moves.
     'def kcA2 : Nat := mul ten (add four four)', 'def kcA2 : Nat := mul ten (add four two)',
     'kc_tick2'),
    ('X64InvokeSysvLeaf',
     ['iv_slot', 'iv_rdx', 'iv_sysv'],
     # rdx reads the wrong register.
     '(val (bsOfNat w64 (iregs s2 u5))) := lowK_resp', '(val (bsOfNat w64 (iregs s2 u4))) := lowK_resp',
     'iv_rdx'),
    ('KMap',
     ['km_upd_other', 'km_upd_eq', 'km_ne', 'km_keep_b', 'km_keep_l', 'km_check_pres', 'km_z', 'km_zl', 'km_lt_of', 'km_one_of', 'km_le_of', 'km_and', 'km_dec', 'km_yn', 'km_acc_yes', 'km_spec_yes', 'km_spec_no', 'km_mem_b', 'km_mem_l', 'km_check_mem', 'km_low', 'km_x0', 'km_x1', 'km_x2', 'km_neb', 'km_src_ne', 'km_src', 'km_t_regs', 'km_t_pres', 'km_t_slot', 'km_t_mem', 'km_r16', 'km_st_check', 'km_st_write', 'km_cost_no', 'km_cost_yes', 'km_run_yes', 'km_run_no', 'km_run', 'km_run_isa', 'km_res_pres', 'km_res_ok', 'km_reject', 'km_success', 'km_frame', 'km_other', 'km_outside', 'km_entry_good', 'km_good_t', 'km_safe', 'km_after_fence'],
     # The accepted-map cost changes.
     '(mk (add ten six) zero one two one)', '(mk (add ten five) zero one two one)',
     'km_cost_yes'),
    ('X64ResetSource',
     ['rs_e7', 'rs_source'],
     # The source register reads one, not zero.
     'theorem rs_e7 (j : Tenant) (x : XSt) (h : RCallJ j x) : Eq Nat (rsR x zero)', 'theorem rs_e7 (j : Tenant) (x : XSt) (h : RCallJ j x) : Eq Nat (rsR x one)',
     'rs_e7'),
    ('NatKLoad',
     ['ki_w4', 'ki_de_sw', 'ki_de_int', 'ki_de', 'ki_cong4', 'ki_w4at', 'ki_addr', 'ki_fw_load', 'fetchW_load', 'stepsF_ext', 'execution', 'ki_lt_irr', 'ki_beq_self', 'ki_ne', 'ki_low', 'ki_ovr_at', 'ki_valid'],
     # Record stride 4 becomes 3.
     '(kiDec m (add b (mul four k)))', '(kiDec m (add b (mul three k)))',
     'ki_fw_load'),
    ('NatKImage',
     ['history_iff', 'capstone'],
     # and_intro builds R = L where KiCap needs L = R.
     '@and_intro (Eq (List KOb) L R) (Eq (List Cost) (map KOb Cost (snd Nat Cost) L)', '@and_intro (Eq (List KOb) R L) (Eq (List Cost) (map KOb Cost (snd Nat Cost) L)',
     'capstone'),
    ('X64DispatchDecoded',
     ['disp_decoded'],
     # The decoded bytes are empty.
     'XDecodes dispProg dispatchBytes :=', 'XDecodes dispProg bsnil :=',
     'disp_decoded'),
    ('X64DispatchPlans',
     ['competitor', 'reload_size', 'dispatch_size', 'text_size'],
     # The competitor jump target moves.
     '(xjmp (ofNat five))', '(xjmp (ofNat four))',
     'competitor'),
    ('X64CarveRun',
     ['xc_alloc', 'xc_post', 'gok_seq', 'xc_yes', 'xc_okC', 'xc_okN', 'xc_okY', 'xc_gs', 'xc_hc0', 'xc_hI', 'xc_hit', 'xc_nz', 'xc_miss', 'xc_gen', 'carve_srun_w', 'carve_srun'],
     # Fit count 26 becomes 25.
     'pick Nat b (add (add kcN16 seven) three) (add seven six)', 'pick Nat b (add (add kcN16 seven) two) (add seven six)',
     'xc_hit'),
    ('X64InvokeWrapT',
     ['wt_facts', 'wt_mk', 'wt_run', 'wt_K1', 'wt_B', 'wt_wrapper'],
     # Swap the conjunct witnesses.
     '(@and_intro D E d e)', '(@and_intro D E e d)',
     'wt_mk'),
    ('X64Service',
     ['sv_lk', 'sv_rdx', 'sv_rax', 'sv_resp', 'sv_bound', 'sv_frame', 'sv_post', 'sv_ltle', 'sv_pack', 'sv_run', 'sv_execute', 'sv_every_return'],
     # Frame memory fact from the wrong state.
     '(sr_mem hr a)', '(sr_mem h0 a)',
     'sv_frame'),
    ('NatKAccessReset',
     ['kar_lit', 'ri_mk', 'ri_1', 'ri_2', 'ri_3', 'ri_4', 'ri_5', 'ri_6', 'ri_7', 'ri_8', 'ri_9', 'ka_ro', 'ka_rpick', 'ka_r0', 'ka_r1', 'ka_r2', 'ka_r3', 'ka_r4', 'ka_r5', 'ka_r6', 'ka_r7', 'ka_r8', 'ka_rcov0', 'ka_rcov', 'ka_rstart', 'ro_inv', 'ro_wr', 'reset_prefix', 'ka_ex_reset'],
     # Reset literal register changes.
     'def kaR1 : IList := icons (ib (li gr17 zero)) kaR2', 'def kaR1 : IList := icons (ib (li gr17 one)) kaR2',
     'kar_lit'),
    ('X64DispatchSysv',
     ['disp_sysv'],
     # Footprint arguments are swapped.
     '(fpr : bd_footprint ms u)', '(fpr : bd_footprint u ms)',
     'disp_sysv'),
    ('X64CarveSysv',
     ['carve_sysv'],
     # Word width u64 becomes u32.
     '(eq_refl u64) s sr', '(eq_refl u32) s sr',
     'carve_sysv'),
    ('KBootPagesBase',
     ['kno', 'kand_l', 'kand_r', 'kp2_val'],
     # Permission bit changes.
     '(fun (k : Nat) (r : N) => n0 r)', '(fun (k : Nat) (r : N) => n1 r)',
     'kp2_val'),
    ('FrontMachineCorrect',
     ['fm_hd_at', 'fm_rep_out', 'fm_rep_one', 'fm_len_txt', 'fm_inv_mk', 'fm_inv_elim', 'fm_exit_nil', 'fm_exit', 'fm_pos', 'fm_pair_eta', 'fm_bound', 'fm_w_one', 'fm_step_w', 'fm_step', 'fm_init', 'fm_front_correct', 'fm_nz_ne', 'fm_nzb', 'fm_atb', 'fm_front_ex1', 'fm_front_then_compile'],
     # Input bound 64 becomes 16.
     'fm_front_correct zero fsN64 fsEx1', 'fm_front_correct zero fsN16 fsEx1',
     'fm_front_ex1'),
    ('X64RetireHandoff',
     ['kq_le', 'kq_eqN', 'kq_data', 'kq_w', 'kq_reset', 'quota_handoff'],
     # Tenants are swapped.
     'def kqJob : Bit -> Tenant := fun (i : Bit) => pick Tenant i tb ta', 'def kqJob : Bit -> Tenant := fun (i : Bit) => pick Tenant i ta tb',
     'kq_data'),
    ('TsoLogic',
     ['and_intro', 'and_left', 'and_right', 'or_inl', 'or_inr', 'ex_intro', 'eq_refl', 'eq_symm', 'eq_trans', 'eq_congr', 'eq_subst', 'holds_yes', 'and_split', 'beq_refl', 'beq_complete'],
     # Conjunct witnesses are swapped.
     '(fun (b : Bit) (h : Holds b) => and_intro holds_yes h)', '(fun (b : Bit) (h : Holds b) => and_intro h holds_yes)',
     'and_split'),
    ('X64DispatchObj',
     ['obj_of', 'disp_native_p', 'disp_exactObject'],
     # Data mutant at obj_of.
     'def dobK : Bytes -> Bytes -> BR := fun (sym B : Bytes) => brok (elfObj sym B etnil)', 'def dobK : Bytes -> Bytes -> BR := fun (sym B : Bytes) => brerr',
     'obj_of'),
    ('X64CarveObj',
     ['kc_native', 'kc_bytes', 'kc_text_vals', 'carve_exactObject', 'carve_exact'],
     # Data mutant at carve_exactObject.
     'def kcobK : Bytes -> Bytes -> BR := fun (sym B : Bytes) => brok (elfObj sym B etnil)', 'def kcobK : Bytes -> Bytes -> BR := fun (sym B : Bytes) => brerr',
     'carve_exactObject'),
    ('X64CarveDecoded',
     ['carve_decoded'],
     # Data mutant at carve_decoded.
     'kc_bytes) kc_text_vals', 'kc_bytes) kc_bytes',
     'carve_decoded'),
    ('KPagesWire',
     ['kw_wire', 'kw_ex'],
     # Data mutant at kw_wire.
     '(wire pr img a b ok ha hb)', '(wire pr img a b ok hb ha)',
     'kw_wire'),
    ('NatKTraceTotal',
     ['kt_call_total_t', 'kt_allin', 'kt_total_t', 'kt_reg_total'],
     # Data mutant at kt_reg_total.
     'k (natSub n256 one) (eq_refl n256)', 'k (natSub n256 two) (eq_refl n256)',
     'kt_reg_total'),
    ('KPagesPredictSpec',
     ['kp_elim_bind', 'kp_force', 'kp_cong', 'kp_engine', 'kp_prediction'],
     # Data mutant at kp_force.
     '(fun (k : Nat) (r : BS) => bsTail r) three', '(fun (k : Nat) (r : BS) => bsTail r) two',
     'kp_force'),
    ('KPagesPinned',
     ['kp_kle', 'kp_le_val', 'kp_le_pick', 'kp_pick_cong', 'kp_pk', 'kp_pte_val', 'kp_nx_val', 'kp_cr3_val', 'kp_holds_symm', 'kp_and_i', 'kp_allR_i', 'kp_allT_i', 'kp_beq_i', 'kp_leaf', 'kp_z', 'kp_pte_e', 'kp_pte_e_val', 'kp_nx_e', 'kp_level', 'kp_v0', 'kp_v1', 'kp_v2', 'kp_v3', 'kp_cr3', 'kp_tenant', 'kp_accept'],
     # Data mutant at kp_v0.
     'def kpC1 : N := n1 nz', 'def kpC1 : N := n0 (n1 nz)',
     'kp_v0'),
    ('ImgDecode',
     ['id_rowv', 'id_row4', 'id_hrow', 'id_inv', 'id_step', 'id_int', 'id_dec_b', 'id_dec', 'id_rr_ok', 'id_rr_refl', 'id_bind', 'id_hb', 'id_pick', 'id_rr_len', 'id_ofU', 'id_xle', 'id_li', 'id_ins', 'id_xlen', 'id_klen', 'id_start', 'id_tgt', 'id_from', 'id_low', 'id_low_ka'],
     # Data mutant at id_rowv.
     '(pick KI (beq O one) (kbas (iadd A B C))', '(pick KI (beq O one) (kbas (isub A B C))',
     'id_rowv'),
    ('X64SysBase',
     ['gsk_intro', 'gs_refl', 'gs_trans', 'gs_one'],
     # Data mutant at gs_refl.
     'gp F pc pc s s ms c0 zero h', 'gp F pc pc s s ms c0 one h',
     'gs_refl'),
    ('BytesBase',
     ['bs_low_ncons', 'bs_shr_ncons'],
     # Data mutant at bs_low_ncons.
     '(fun (r : N) => eq_refl yes) (fun (r : N) => eq_refl no)', '(fun (r : N) => eq_refl no) (fun (r : N) => eq_refl yes)',
     'bs_low_ncons'),
    ('NatExecBase',
     ['eval_skip', 'no_yes_false', 'andB_left', 'andB_right', 'straight_eval', 'costBeq_sound'],
     # Data mutant at eval_skip.
     '(steps_refl inil (ofNat zero) st)', '(steps_refl inil (ofNat one) st)',
     'eval_skip'),
    ('FrontArith',
     ['fa_dbl', 'fa_pow_step', 'fa_pow_mono', 'fa_pow_le', 'fa_end_w', 'fa_128_32', 'fa_33_w', 'fa_b_std', 'fa_ew', 'fa_128', 'fa_bbw', 'fa_w32', 'fa_lt_le', 'fa_lt_end_w', 'fa_add1', 'fa_emit_ok', 'fa_pickP', 'fa_code_le', 'fa_tmpl_le', 'fa_eqtest_ok', 'fa_kwcode_ok', 'fa_chain_ok', 'fa_room_k', 'fa_g_mk', 'fa_ne_g', 'fa_fl_g', 'fa_numemit_ok', 'fa_flush_ok', 'fa_dig', 'fa_digtest_ok', 'fa_body_ok', 'fa_emit_std', 'fa_chain_std', 'fa_flush_std', 'fa_body_std', 'fa_lo_13', 'fa_ex1', 'fa_ex1_run', 'fa_ex1_eval'],
     # Data mutant at fa_flush_ok.
     '(room : Lt (add (sregs s two) eight) E) : fslOKg W E (sseq fmFlush', '(room : Lt (add (sregs s two) six) E) : fslOKg W E (sseq fmFlush',
     'fa_flush_ok'),
    ('FrontSafeLink',
     ['fsl_basic', 'fsl_skip', 'fsl_seq', 'fsl_ifz_z', 'fsl_ifz_nz', 'fsl_w_z', 'fsl_w_nz', 'fsl_ifz_lf', 'fsl_run_lf', 'fsl_run_loop', 'fsl_run_eval'],
     # Data mutant at fsl_run_loop.
     '    (succ n) n (le_refl n)', '    n n (le_refl n)',
     'fsl_run_loop'),
    ('ImgObjectSpec',
     ['ios_code', 'ios_clone'],
     # Data mutant at ios_code.
     '  Ex XL (fun (B : XL) => And (Eq XLR (lowerA (trL C) (xlapp epi (x1 xret))) (xlrok B))', '  Ex XL (fun (B : XL) => And (Eq XLR (lowerA (trL C) (x1 xret)) (xlrok B))',
     'ios_code'),
    ('ArchPairedRole',
     [],
     # Data mutant at pp_offN.
     'roleRec (fun (r : Role) => N) ppx1640 ppx19050', 'roleRec (fun (r : Role) => N) ppx1640 rinvoke',
     'pp_offN'),
    ('X64DispatchLowRun',
     ['dl_stepE', 'st_s1', 'st_s3', 'st_s6', 'st_s7', 'e_s2', 'e_s4', 'e_s7', 'run5', 'jz_next', 'tail_z', 'tail_n', 'dl_lcancel', 'dl_8pos', 'dl_mcancel', 'dl_n8', 'dl_neq_no', 'n_pc', 'n_pp', 'n_pd', 'ld_val', 'mem7', 'run_c', 'run', 'dl_beq', 'dl_vpick', 'dl_pc', 'dl_m8', 'dl_a8', 'dl_at_val', 'dl_bitL', 'dl_bitZ', 'dl_rhs_eq', 'dl_w_eq', 'dl_hk', 'dl_vP', 'dl_vQ', 'dl_vw', 'dl_fp', 'dl_frame', 'execute'],
     # Data mutant at dl_rhs_eq.
     '(sregs (dlView t) zero) (sregs (dlView t) two))', '(sregs (dlView t) zero) (sregs (dlView t) one))',
     'dl_rhs_eq'),
    ('FrontSafe',
     ['fsf_wf_r', 'fsf_le_d10', 'fsf_acc_bound', 'fsf_next', 'fsf_digit', 'fsf_len_app', 'fsf_step_len', 'fsf_stream', 'fsf_res_mk', 'fsf_cap', 'fsf_lt0_32', 'fsf_last', 'fsf_invw_mk', 'fsf_step_w', 'fsf_e1', 'fsf_tail_ok', 'fsf_loop_ok', 'fsf_scan', 'fsf_init_ok', 'fsf_init_inv', 'fsf_front_safe_at'],
     # Mutant at fsf_front_safe_at.
     '(fsf_init_inv txt inn cs hz st hin hlen)', '(fsf_init_inv txt inn cs hz st hin hin)',
     'fsf_front_safe_at'),
    ('FrontSafeStd',
     ['fsf_tmpl5', 'fsf_kwz1', 'fsf_zeros_len', 'fsf_le_app', 'fsf_step5', 'fsf_ac', 'fsf_run5', 'fsf_t5_app', 'fsf_t5_flush', 'fsf_t5_kw', 'fsf_lex5', 'fsf_ser_len', 'fsf_p_pos', 'fsf_lt_dbl', 'fsf_text_g', 'fsf_text', 'fsf_f5g', 'fsf_g_add', 'fsf_g_mono', 'fsf_g_pow', 'fsf_room_g', 'fsf_ser_in', 'fsf_room', 'fsf_lo', 'fsf_front_safe', 'fsf_ex1_ser', 'fsf_tt', 'fsf_ex1_small', 'fsf_ex1_wf', 'fsf_5_w', 'fsf_ex1_safe'],
     # Mutant at fsf_g_add.
     '(add_assoc (fsfG a) (fsfG b) eight)', '(add_assoc (fsfG b) (fsfG a) eight)',
     'fsf_g_add'),
    ('X64ResetPaired',
     ['rp_le', 'rp_eqN', 'rp_hiN', 'rp_div', 'rp_arg', 'rp_post', 'rp_walk', 'rp_active', 'rp_paired'],
     # Mutant at rp_arg.
     '(l : RpLay b j) : Eq Nat (natDiv (entry b (add (kroot j) six) three) u8)', '(l : RpLay b j) : Eq Nat (natDiv (entry b (add (kroot j) six) four) u8)',
     'rp_arg'),
    ('X64PairedPredict',
     ['interp_span', 'kgi_cong', 'prediction'],
     # Mutant at kgi_cong.
     '(kgInterpret M z zero n2 g2)) ea', '(kgInterpret M z zero n2 g2)) en',
     'kgi_cong'),
    ('X64PairedService',
     ['sp_val', 'ps_at', 'ps_rspN', 'ps_rsp', 'ps_lt', 'ps_le_lt', 'ps_ofu', 'ps_small', 'ps_base', 'ps_fit', 'ps_hget', 'ps_g0', 'ps_g1', 'ps_g2', 'ps_g3', 'ps_reg', 'ps_loaded', 'ps_len', 'ps_hsp', 'g_srel', 'g_wreg', 'g_fword', 'g_wmem', 'g_fmw', 'ps_srel', 'ps_wreg', 'ps_fword', 'ps_memory', 'ps_wmem', 'ps_fmword', 'ps_low4', 'ps_on', 'pss_sup', 'start_ok', 'execute', 'ps_reply', 'same_receipt', 'predicted_return'],
     # Mutant at g_srel.
     '(fun (r : Nat) => ofU_val (R r))', '(fun (r : Nat) => ofU_val (M r))',
     'g_srel'),
    ('X64PlacementSpan',
     ['pl_le', 'pl_cmul', 'pl_csub', 'stack', 'pl_iff2', 'pl_subsub', 'pl_flo', 'pl_fhi', 'frame_bytes', 'pl_v8', 'pl_m8', 'pl_b8', 'scaled', 'pl_cancel', 'pl_shift', 'pl_j8', 'pl_yb', 'pl_c1', 'pl_c2', 'pl_c3', 'pl_sa', 'pl_ltrw', 'span_a', 'span_b0', 'span_b', 'span_c', 'span', 'payload_word', 'pl_mono_r', 'pl_lin', 'pl_get', 'read_bound', 'pl_vbound', 'memory'],
     # Mutant at pl_cmul.
     'Eq Nat (mul a b) (mul c d) :=', 'Eq Nat (mul a b) (mul d c) :=',
     'pl_cmul'),
    ('RvInt',
     ['ri_lt_zero', 'ri_one', 'ri_char_pos', 'ri_t_mod', 'ri_char_neg', 'ri_mod_char', 'ri_mod_lt', 'ri_dm_neg', 'ri_dm', 'ri_ex_mod', 'ri_ex_div', 'ri_ex_pos', 'ri_ex_char'],
     # Mutant at ri_mod_char.
     '(fun (m : Nat) => natSub (pred d) (natMod m d)) x', '(fun (m : Nat) => natSub d (natMod m d)) x',
     'ri_mod_char'),
    ('Rv64Shape',
     ['r6_err_ok', 'r6_ok_inj', 'r6_nb_inv', 'reg_ok', 'r6_pk_inv', 'lowerB_li', 'r6_inv3', 'lowerB_add', 'lowerB_sub', 'r6_inv2', 'lowerB_ld', 'lowerB_st', 'lowerB_fence', 'lowerB_ldw', 'lowerB_stw', 'r6_home_nz', 'rel_reg', 'rel_rd', 'r6_ex_inv_add', 'r6_ex_inv_ld'],
     # Mutant at r6_inv2.
     'And (Le q r6n26) (Eq R6L L (F (add five p) (add five q))))', 'And (Le q r6n26) (Eq R6L L (F (add five q) (add five p))))',
     'r6_inv2'),
    ('Rv64Rel',
     ['upd_miss_b', 'upd_hit_b', 'home_comm', 'home_beq', 'home_ne3', 'home_ne4', 'home_ne4r', 'eqb_same', 'rel_mk', 'rel_gpx', 'rel_rest', 'rel_word', 'rel_r3', 'rel_mem', 'rel_mword', 'rel_room', 'rel_set', 'rel_congr', 'rd_set', 'rel_room_le', 'r6_ex_home', 'r6_ex_rdset', 'r6_ex_rel0', 'r6_ex_relset'],
     # Mutant at rel_set.
     '(fun (c : Bit) => Eq Nat (pick Nat c v (rsx t (add five r))) (pick Nat c v (sregs s r)))', '(fun (c : Bit) => Eq Nat (pick Nat c v (rsx t (add five r))) (pick Nat c (sregs s r) v))',
     'rel_set'),
    ('X64DispatchReload',
     ['rl_or', 'rl_andl', 'rl_andr', 'rl_andi', 'rl_al', 'rl_hitf', 'rl_read', 'st_z1', 'st_z3', 'st_z4', 'st_n1', 'st_n3', 'st_n4', 'e_z2', 'e_z4', 'e_n2', 'e_n4', 'rl_run5', 'rl_jz', 'rtail_z', 'rtail_n', 'rz_val', 'rn_val', 'rl_mem', 'mem_z', 'mem_n', 'rsp_z', 'rsp_n', 'reload_c', 'reload_run'],
     # Mutant at rz_val.
     'Eq N (xr (rz3 t) dq10) (xr t dq2)', 'Eq N (xr (rz3 t) dq10) (xr t dq1)',
     'rz_val'),
    ('TsoRetry',
     ['rt_c2', 'rt_and', 'rt_len', 'rt_get', 'rt_take', 'rt_drop', 'rt_eqL', 'rt_pow', 'rt_all', 'rt_mul_one', 'rt_tw', 'rt_sh', 'rt_addsh', 'rt_d', 'rt_dok', 'rt_blocks', 'rt_twin', 'rt_accept_lift', 'rt_andL', 'rt_andR', 'rt_eqL_sound', 'rt_layout', 'rt_pickE', 'rt_flow_const', 'rt_edges', 'rt_edges_bin', 'rt_reg_accept', 'rt_reg_unary', 'rt_reg_hook_off', 'rt_reg_mut11', 'rt_reg_mut14', 'rt_reg_mut20', 'rt_reg_mut59', 'rt_reg_mut64', 'rt_reg_mut66', 'rt_reg_mut71', 'rt_reg_mut72', 'rt_reg_mut73', 'rt_reg_mut74', 'rt_reg_mut77', 'rt_reg_mut82', 'rt_reg_mut84', 'rt_reg_mut89', 'rt_reg_mut22', 'rt_reg_short'],
     # Mutant at rt_flow_const.
     '(rtMkE rtK64 (rtInc first count)', '(rtMkE rtK74 (rtInc first count)',
     'rt_flow_const'),
    ('X64ResetDirty',
     ['rd_y0', 'rd_y1', 'rd_y2', 'rd_n10', 'rd_n20', 'rd_n21', 'rd_r77', 'rd_r66', 'rd_rss', 'rd_r67', 'rd_rs7', 'rd_rs6', 'rd_pk', 'rd_pn', 'rd_w', 'rd_t1', 'rd_t2', 'rd_t3', 'rd_t4', 'rd_g7', 'rd_g6', 'rd_gs', 'rd_tables', 'rd_active', 'rd_prep', 'rd_dirty'],
     # Mutant at rd_t4.
     'pick N (neq a (raA j (n0 (n1 nz)))) raN227 (d a)', 'pick N (neq a (raA j (n0 (n1 nz)))) raN39 (d a)',
     'rd_t4'),
    ('X64DispatchRSafe',
     ['rc_f0', 'rc_f1', 'rc_f2', 'rc_f3', 'rc_f4', 'rc_f5', 'rc_f6', 'rc_f7', 'rsr3Z', 'rsrZ', 'rsr3N', 'rsrN', 'rrun_z', 'rrun_n', 'rtr', 'rsafe_run', 'native_dominates'],
     # Mutant at rrun_z.
     'RRun wb kb gp F s (rIZ s) yes (add eight two) :=', 'RRun wb kb gp F s (rIZ s) yes (add eight one) :=',
     'rrun_z'),
    ('KPagesEnvAccept',
     ['ks_all_app', 'ks_v8', 'ks_lit', 'ks_word', 'ks_o1', 'ks_o2', 'ks_bpone', 'ks_bp', 'ks_fixed', 'ks_env_accept_def', 'ks_l', 'ks_r', 'ks_r1', 'ks_r2', 'ks_r3', 'ks_r4', 'ks_shim', 'ks_exit', 'ks_env_layout', 'ks_pi_accept', 'filter_sound'],
     # Mutant at ks_o1.
     'def ksBpQ1 : Bit -> N := fun (i : Bit) => pick N i (n0 ', 'def ksBpQ1 : Bit -> N := fun (i : Bit) => pick N i (n1 ',
     'ks_o1'),
    ('Rv64Basic',
     ['allseq_app', 'allseq_one', 'allseq_opt', 'allseq_optA', 'liS_seq', 'rel_eqT', 'simb_L', 'sim_li', 'r6beq_symm', 'r6cong2', 'r6p_pow2', 'r6lt_pow2', 'r6lt1', 'land_k0', 'land_full', 'r6predW_lt', 'zcp_m1', 'wr_m1', 'r6sM_eq', 'r6sM1', 'r6sM0', 'r6sub_le', 'sub_val', 'rd_miss', 'x_miss', 'r6ne4', 'r6exL1', 'r6ex_add', 'sim_add', 'r6ex_sub', 'sub_core', 'sim_sub', 'addr_lt', 'r6nz3', 'addr_eq', 'a2_x', 'a2_m', 'a2_rd', 'r6ex_ld', 'ld_core', 'allseq3', 'sim_ld', 'beq_addr', 'beq_mul8', 'beq_off', 'upd_cong', 'r6ex_st', 'st_core', 'sim_st', 'sim_basic', 'r6_ex_sim_add', 'r6_ex_sim_sub', 'r6_ex_sim_fence', 'r6_ex_landfull'],
     # Mutant at r6cong2.
     '(eb : Eq Nat b b2) : Eq Nat (f a b) (f a2 b2) :=', '(eb : Eq Nat b b2) : Eq Nat (f a b) (f a2 b) :=',
     'r6cong2'),
    ('Rv64Lay',
     ['rir_err_ok', 'riok_inj', 'rir_pick_ok', 'orB_no', 'notB_no', 'iz_sub_le', 'r6tgt_ok', 'tgt_bind_inv', 'r6_pkn_inv', 'tgt_is', 'r6lowerI_bz', 'r6lowerI_jmp', 'r6lowerI_len', 'r6start_len', 'r6start_zero', 'r6start_succ', 'lbind_inv', 'lay_len', 'lay_app', 'lay_succ', 'lay_tail', 'lay_cons', 'r6lowerFrom_layout', 'r6_ex_layout', 'r6_ex_start_succ'],
     # Mutant at lay_len.
     '(hp : Eq Nat (r6len pre) a) : Eq Nat (r6len (r6app b0 pre)) (add n a) :=', '(hp : Eq Nat (r6len pre) a) : Eq Nat (r6len (r6app b0 pre)) (add a n) :=',
     'lay_len'),
    ('Rv64Run',
     ['r6srun_refl', 'r6srun_step', 'r6srun_toSteps', 'r6ofnat_sn', 'r6jmp_arith', 'r6nn_eq', 'r6iget_lt', 'r6ofnat_inj', 'r6tg', 'r6sout_pre', 'r6rs_cast', 'r6fetch_P', 'r6hp_sub', 'r6cb_steps', 'r6sim_cb', 'r6sim_cj', 'r6next_bz', 'r6sim_bzc', 'r6sim_cz', 'r6sim_k', 'r6slot', 'r6sim', 'r6sim_halt', 'r6lowerA_correct', 'r6nb_ok', 'r6nb3', 'r6nb2', 'r6rvLen_add', 'r6rvLen_sub', 'r6rvLen_ld', 'r6rvLen_st', 'r6rvLen_fence', 'r6rvLen_bz', 'r6rvLen_jmp', 'r6pos_app', 'r6liS_len_pos', 'r6rvLen_ib', 'r6li_posv', 'r6li_pos', 'r6rvLen_li', 'r6_ex_srun', 'r6_ex_halt', 'r6_ex_rvLen_add'],
     # Mutant at r6hp_sub.
     ': Eq R6L P (r6app pre (r6app b2 post)) :=', ': Eq R6L P (r6app pre (r6app post b2)) :=',
     'r6hp_sub'),
    ('FrontLink',
     ['fl_n64', 'fl_w', 'fl_safe_b', 'fl_safe', 'fl_widen', 'fl_srun_cast', 'fl_append', 'fl_run_intro', 'fl_run_elim', 'path_intro', 'path_run', 'path_prot', 'fl_closed_prot', 'path_closed', 'path_trans', 'path_cast', 'fl_path_refl', 'fl_fetch_eq', 'fl_single_prot', 'single', 'fl_bz_t', 'fl_bz_f', 'fl_jmp', 'fl_pm_basic', 'fl_pm_skip', 'fl_pm_seq', 'fl_pm_ifz', 'fl_pm_ifnz', 'fl_pm_wz', 'fl_pm_wnz', 'run_path_of_le', 'run_link_of_le', 'run_link', 'run_whole', 'fl_ex_run', 'fl_ex_whole', 'fl_ex_closed'],
     # Mutant at fl_bz_f.
     '@eq_subst Bit (beq (sregs s r) zero) no (fun (bb : Bit) => FlPath', '@eq_subst Bit (beq (sregs s r) zero) yes (fun (bb : Bit) => FlPath',
     'fl_bz_f'),
    ('FrontResource',
     ['frs_kw_le', 'frs_lex_step', 'frs_lex_aux', 'frs_lex_length', 'frs_ex_lex', 'frs_some', 'frs_c2', 'frs_c3', 'frs_cf', 'frs_cs', 'frs_ci', 'frs_cw', 'frs_ca', 'frs_parse_ind', 'frs_comb', 'frs_comb1', 'frs_app_ge', 'frs_pz', 'frs_rep4_ge', 'frs_len_nums', 'frs_ifz_cl', 'frs_while_cl', 'frs_asm_cl', 'frs_pc', 'frs_flen_app', 'frs_l5', 'frs_ss10', 'frs_two_sl', 'frs_pair_sl', 'frs_asm_sl', 'frs_ps', 'frs_parseN_bounds', 'frs_mul5_mono', 'frs_parse_bounds', 'frs_ex_bounds', 'frs_ten', 'frs_digit_arithmetic', 'frs_ex_digit', 'frs_d2_rep4', 'frs_aa_core', 'frs_asm_arithmetic', 'frs_ex_asm'],
     # Mutant at frs_kw_le.
     'fsTcons (fsTkw k) fsTnil) o)) one', 'fsTcons (fsTkw k) fsTnil) o)) zero',
     'frs_kw_le'),
    ('FrontResourceCursors',
     ['frc_out_le', 'frc_frontend_cursors', 'frc_frontend_below', 'frc_ex_below'],
     # Mutant at frc_frontend_cursors.
     '(le_add_r inn (fsLen (fsXOut x)))', '(le_refl inn)',
     'frc_frontend_cursors'),
    ('SelfHostStage1',
     ['sh1_spec', 'sh1_fixpoint', 'sh1_correct_self', 'sh1_optimal', 'sh1_pow', 'sh1_k', 'sh1_abi', 'sh1_ex_fixpoint'],
     # Mutant at sh1_k.
     'is_times w5 w4 sn5 sn4', 'is_times w5 w4 sn4 sn5',
     'sh1_k'),
    ('S1Data',
     ['s1_enc_length', 's1_stk_cons', 's1_outW_cons', 's1_wtW_cons', 's1_stk_length', 's1_ex_stk', 's1_ex_wt'],
     # Mutant at s1_enc_length.
     '(fun (a b : Nat) => cons one (cons a (cons b nil)))', '(fun (a b : Nat) => cons one (cons a nil))',
     's1_enc_length'),
    ('S1Good',
     ['s1_good_mk', 's1_at_range', 's1_at_split', 's1_mem_eq', 's1_at_eq', 's1_good_same', 's1_good_top', 's1_good_pop', 's1_good_read', 's1_push_core', 's1_good_push', 's1_out_core', 's1_good_out', 's1_ex_good', 's1_ex_pushed'],
     # Mutant at s1_push_core.
     '(le_trans (cBb c) (cSB c) (sregs st eight) gB sbL)))))', '(le_trans (cBb c) (cSB c) (sregs st eight) gB gB)))))',
     's1_push_core'),
    ('S1Prog',
     ['s1_ex_sizes'],
     # Mutant at s1_ex_sizes.
     '(s1st eight rb) (s1add eight eight five)))))))', '(s1st eight rb) (s1sub eight eight five)))))))',
     's1_ex_sizes'),
    ('S1Scan',
     ['s1_runs_mono', 's1_lvl', 's1_gt6', 's1_ar2', 's1_ar2b', 's1_ar3', 's1_dbl', 's1_rep4', 's1_le_pred', 's1_ser_pos', 's1_si_mk', 's1_si_at', 's1_scan_gen', 's1_step_tag', 's1_scan_cases', 's1_scan_step', 's1_loop_exit', 's1_loop_pos', 's1_loop_step', 's1_scan_spec', 's1_ex_scan'],
     # Mutant at s1_scan_cases.
     '(cons two (cons r nil)) one two hi', '(cons two (cons r nil)) one one hi',
     's1_scan_cases'),
    ('S1Copy',
     ['s1_gt_ne', 's1_upd_gt', 's1_upd_ne', 's1_ci_mk', 's1_veq', 's1_copy_core', 's1_ncases', 's1_copy_exit', 's1_copy_step', 's1_copy_pos', 's1_copy_spec', 's1_ex_copy'],
     # Mutant at s1_copy_core.
     '(@eq_congr Nat Nat (sregs st three) n pred h3)', '(@eq_congr Nat Nat (sregs st three) n succ h3)',
     's1_copy_core'),
    ('S1Cases',
     ['s1_mp_mk', 's1_lt_one_add', 's1_tot_len', 's1_out_fits', 's1_at_snoc', 's1_upd_out', 's1_jmp_case', 's1_ex_jmp', 's1_seq_lf', 's1_dne', 's1_rf_at', 's1_ne_mk', 's1_ne8', 's1_ne10', 's1_emit_copy', 's1_basic_case', 's1_asm_case'],
     # Mutant at s1_jmp_case.
     '(sregs st fmNine) four three zero x s1Yes o)', '(sregs st fmNine) four four zero x s1Yes o)',
     's1_jmp_case'),
    ('S1Push',
     ['s1_nq', 's1_pf_r3', 's1_pf_r4', 's1_pf8', 's1_pf_at', 's1_pf_mem', 's1_pf_reg', 's1_good_push2', 's1_push_k', 's1_push_last', 's1_ex_push'],
     # Mutant at s1_pf_mem.
     'three two (s1PR4 k st rb) x s1Yes o)', 'three three (s1PR4 k st rb) x s1Yes o)',
     's1_pf_mem'),
    ('S1Seq',
     ['s1_asm_app', 's1_vi_eq', 's1_valid2', 's1_seq_wt', 's1_seq_tot', 's1_seq_bounds', 's1_seq_case', 's1_ex_seqw'],
     # Mutant at s1_seq_case.
     '(hR eight s1Yes) (hR fmNine s1Yes)', '(hR fmNine s1Yes) (hR eight s1Yes)',
     's1_seq_case'),
    ('S1While',
     ['s1_m4_at', 's1_m4_out', 's1_tot3', 's1_valid_cj', 's1_wh_wt', 's1_wh_vi', 's1_fits', 's1_while_case', 's1_ex_br'],
     # Mutant at s1_while_case.
     '(s1_wh_wt (s1Sz s) (s1WtW W))', '(s1_wh_wt (s1WtW W) (s1Sz s))',
     's1_while_case'),
    ('TsoSpin',
     ['idle_nh', 'window_nh', 'sp_bit_dec', 'sp_nat_dec', 'sp_pick_yes', 'sp_pick_no', 'sp_pick_eq', 'sp_pick_ne', 'sp_nsym', 'sp_one_nz', 'sp_cons_nil', 'sp_snoc_cons', 'sp_snoc_nil', 'sp_data_snoc', 'sp_rb_pick', 'sp_rb_aux', 'sp_forward', 'sp_rb_snoc', 'sp_read_snocX', 'sp_read_snocY', 'act_tstep', 'quiet_nh', 'quiet_nil', 'quiet_mk', 'busy_rd', 'busy_or', 'busy_mk', 'bor_held', 'bor_pend', 'sp_bor_data', 'sp_bor_nil', 'free_acquire', 'failed_cas_noop', 'bs_left', 'bs_right', 'sp_flush_busy', 'busy_step', 'sp_nth_set_eq', 'sp_nth_set_ne', 'maintain', 'step_inv', 'trace_inv', 'move_step', 'run_reach', 'run_join', 'sp_start_nil', 'init_inv', 'owner', 'owner_held', 'mutual_exclusion', 'publication', 'spinlock_plan', 'sp_one_owner', 'sp_rest_owner', 'sp_pending_nq', 'word_iff', 'pending_excludes', 'chkSplit', 'split_cas_two_winners', 'sound_stale', 'chkEarly', 'early_unlock_stale', 'sp_rel_act', 'sp_flush_act', 'release_pending', 'release_frees', 'wl1', 'wm1', 'wl2', 'wm2', 'wl3', 'wm3', 'wl4', 'wm4', 'wl5', 'wm5', 'wl6', 'wm6', 'wl7', 'wm7', 'wl8', 'wm8', 'wl9', 'wm9', 'wl10', 'wm10', 'wl11', 'wm11', 'window_observed'],
     # Mutant at publication.
     'theorem publication (s : St) (hs : Inv s) (i : Nat) (a : Eq Pc (spc s i) pheld) : EqNat (readB (cbuf (hw s) i) (mem (hw s)) Y) (sval s) :=', 'theorem publication (s : St) (hs : Inv s) (i : Nat) (a : Eq Pc (spc s i) pheld) : EqNat (readB (cbuf (hw s) i) (mem (hw s)) X) (sval s) :=',
     'publication'),
    ('TsoRetryTrace',
     ['rt_edge_eq', 'rt_ready_mk', 'rt_dst_pc', 'rt_retire_move', 'rt_env_project', 'rt_retire_pc', 'projects', 'retry_safe', 'rt_fail', 'service_cadence', 'rcl1', 'rcm1', 'rcl2', 'rcm2', 'rcl3', 'rcm3', 'rcj1', 'rcj2', 'rc_ne', 'rc_env', 'rcl4', 'rcl5', 'rc_ready1', 'rc_ready2', 'retry_observed'],
     # Mutant at service_cadence.
     'And (Eq Bit x (beq (rtWrap (succ k)) zero))', 'And (Eq Bit x (beq (rtWrap k) zero))',
     'service_cadence'),
    ('S1Ifz',
     ['s1_valid_c1', 's1_ifz_wt', 's1_tot4', 's1_ifz_bounds', 's1_ifz_tail', 's1_ifz_case', 's1_ex_ifzw'],
     # Mutant at s1_ifz_case.
     '(@eq_trans Nat (sregs st2 s1R15) (sregs st1 two) (ilen (compile s)) (hR2 s1R15 s1Yes) h2)', '(@eq_trans Nat (sregs st2 s1R15) (sregs st1 one) (ilen (compile s)) (hR2 s1R15 s1Yes) h2)',
     's1_ifz_case'),
    ('KPagesProbes',
     ['pb_rf', 'pb_wf', 'pb_fw', 'pb_perm', 'pb_pf', 'pb_idx', 'pb_mod', 'pb_p', 'pb_lift', 'pb_t2', 'pb_t1', 'pb_wa', 'pb_ent', 'pb_one', 'pb_pte', 'pb_nxv', 'pb_va', 'pb_dk', 'pb_last', 'pb_jr', 'pb_cr', 'pb_t', 'kp_probes'],
     # Mutant at kp_probes.
     'def pc4 : N := n0 (n0 (n1 nz))', 'def pc4 : N := n1 (n0 (n1 nz))',
     'kp_probes'),
    ('S1Comp',
     ['s1_runs_iz', 's1_runs_inz', 's1_nz', 's1_tagc', 's1_cc_basic', 's1_cc_seq', 's1_cc_ifz', 's1_cc_while', 's1_cc_asm', 's1_comp_case', 's1_ex_tag'],
     # Mutant at s1_cc_asm.
     's1_nz (natSub (s1Tag st) one) two (', 's1_nz (natSub (s1Tag st) one) one (',
     's1_cc_asm'),
    ('TsoVerusPlan',
     ['vp_put_eq', 'vp_put_ne', 'vp_release', 'vp_acquire', 'vp_preserve', 'vp_trace_inv_all', 'vp_trace_inv', 'vp_early_release_wrong', 'vp_snoc_nonnil', 'vp_pick_same', 'vp_proj_snoc', 'vp_same', 'vp_left_held', 'vp_right', 'vp_cas_case', 'vp_key', 'vp_flush_case', 'vp_local_refine', 'vp_proj_cong', 'vp_view_advance', 'vp_participating', 'vp_step_out', 'vp_refine', 'vp_initial', 'vp_post', 'vp0_inv', 'vp_verified'],
     # Mutant at vp_preserve.
     '(fun (i : Nat) => mkV no (vpPut (vpc s) i pwindow))', '(fun (i : Nat) => mkV no (vpPut (vpc s) i pidle))',
     'vp_preserve'),
    ('TsoLinked',
     ['lk_certificate', 'lk_done_nil', 'lk_observed'],
     # Mutant at lk_certificate.
     '=>\n  And (Reach (hw (start ps m)) (hw t)) (And (cadence zero log)', '=>\n  And (Reach (hw (start ps m)) (hw t)) (And (cadence one log)',
     'lk_certificate'),
    ('TsoVerusTransfer',
     ['transfer', 'transfer_unit'],
     # Mutant at transfer.
     'ih (sim ts m i hi t n hl k', 'ih (sim ts m i hi t n hl ok',
     'transfer'),
    ('S1Main',
     ['s1_inv_mk', 's1_sub_cancel_l', 's1_valid_tl', 's1_valid_hd', 's1_post_sub', 's1_pop_r8', 's1_pop_good', 's1_pop_regs', 's1_mi_comp', 's1_mi_jmp', 's1_main_core', 's1_main_step', 's1_main_exit', 's1_j_step', 's1_j_nz', 's1_j_exit', 's1_main_loop', 's1_ex_inv0'],
     # Mutant at s1_mi_comp.
     'def s1MT : Stmt := s1sq (sifz s1R12 s1CComp s1CJmp) (s1sub s1R19 eight s1R10)', 'def s1MT : Stmt := s1sq (sifz s1R12 s1CComp s1CJmp) (s1sub s1R19 eight s1R11)',
     's1_mi_comp'),
    ('X64InvokeDecoded',
     ['dc_lt_succ', 'dc_all_sound', 'dc_decis', 'dc_sound', 'dc_and', 'bpos_zero', 'bpos_succ', 'bp_next', 'dc_at_of', 'dc_all_step', 'dc_of', 'dv_j', 'dec_movI_v'],
     # Mutant at bpos_succ.
     '(add_assoc (xblen i) (bpos t j) (xblen (xlnth t j))))))', '(add_assoc (bpos t j) (xblen i) (xblen (xlnth t j))))))',
     'bpos_succ'),
    ('X64InvokeDecodedAll',
     ['da0', 'da1', 'da2', 'da3', 'da4', 'da5', 'da6', 'da7', 'da8', 'da9', 'da10', 'da11', 'da12', 'da13', 'da14', 'da15', 'da16', 'da17', 'da18', 'da19', 'da20', 'da21', 'da22', 'da23', 'da24', 'da25', 'da26', 'da27', 'da28', 'da29', 'da30', 'da31', 'da32', 'da33', 'da34', 'da35', 'da36', 'da37', 'da38', 'da39', 'da40', 'da41', 'da42', 'da43', 'da44', 'da45', 'da46', 'da47', 'da48', 'da49', 'da50', 'da51', 'da52', 'da53', 'da54', 'da55', 'da56', 'da57', 'da58', 'da59', 'da60', 'da61', 'da62', 'da63', 'da64', 'da65', 'da66', 'da67', 'da68', 'da69', 'da70', 'da71', 'da72', 'da73', 'da74', 'da75', 'da76', 'da77', 'da78', 'da79', 'da80', 'da81', 'da82', 'da83', 'da84', 'dlen', 'decoded_r', 'decoded'],
     # Mutant at dlen.
     '(eq_refl q370)', '(eq_refl q369)',
     'dlen'),
    ('X64InvokeDec0',
     ['dd0', 'dk0', 'dd1', 'dk1', 'dd2', 'dk2', 'dd3', 'dk3', 'dd4', 'dk4', 'dd5', 'dk5'],
     # Mutant at dk0.
     '(eq_refl ivY0) ', '(eq_refl ivY1) ',
     'dk0'),
    ('X64InvokeDec1',
     ['dd6', 'dk6', 'dd7', 'dk7', 'de8', 'dd8', 'dk8', 'dd9', 'dk9', 'dd10', 'dk10', 'dd11', 'dk11'],
     # Mutant at dk6.
     '(eq_refl ivY6) ', '(eq_refl ivY7) ',
     'dk6'),
    ('X64InvokeDec2',
     ['dd12', 'dk12', 'db13', 'dd13', 'dk13', 'dd14', 'dk14', 'db15', 'dd15', 'dk15', 'dd16', 'dk16', 'dd17', 'dk17'],
     # Mutant at dk12.
     '(eq_refl ivY12) ', '(eq_refl ivY13) ',
     'dk12'),
    ('X64InvokeDec3',
     ['dd18', 'dk18', 'dd19', 'dk19', 'dd20', 'dk20', 'dd21', 'dk21', 'dd22', 'dk22', 'dd23', 'dk23'],
     # Mutant at dk18.
     '(eq_refl ivY18) ', '(eq_refl ivY19) ',
     'dk18'),
    ('X64InvokeDec4',
     ['dd24', 'dk24', 'dd25', 'dk25', 'dd26', 'dk26', 'dd27', 'dk27', 'dd28', 'dk28', 'dd29', 'dk29'],
     # Mutant at dk24.
     '(eq_refl ivY24) ', '(eq_refl ivY25) ',
     'dk24'),
    ('X64InvokeDec5',
     ['db30', 'dd30', 'dk30', 'dd31', 'dk31', 'dd32', 'dk32', 'dd33', 'dk33', 'dd34', 'dk34', 'dd35', 'dk35'],
     # Mutant at dk30.
     '(eq_refl ivY30) ', '(eq_refl ivY31) ',
     'dk30'),
    ('X64InvokeDec6',
     ['dd36', 'dk36', 'db37', 'dd37', 'dk37', 'dd38', 'dk38', 'dd39', 'dk39', 'dd40', 'dk40', 'dd41', 'dk41'],
     # Mutant at dk36.
     '(eq_refl ivY36) ', '(eq_refl ivY37) ',
     'dk36'),
    ('X64InvokeDec7',
     ['dd42', 'dk42', 'dd43', 'dk43', 'db44', 'dd44', 'dk44', 'dd45', 'dk45', 'dd46', 'dk46', 'dd47', 'dk47'],
     # Mutant at dk42.
     '(eq_refl ivY42) ', '(eq_refl ivY43) ',
     'dk42'),
    ('X64InvokeDec8',
     ['db48', 'dd48', 'dk48', 'dd49', 'dk49', 'db50', 'dd50', 'dk50', 'dd51', 'dk51', 'dd52', 'dk52', 'dd53', 'dk53'],
     # Mutant at dk48.
     '(eq_refl ivY48) ', '(eq_refl ivY49) ',
     'dk48'),
    ('X64InvokeDec9',
     ['dd54', 'dk54', 'dd55', 'dk55', 'db56', 'dd56', 'dk56', 'de57', 'dd57', 'dk57', 'db58', 'dd58', 'dk58', 'dd59', 'dk59'],
     # Mutant at dk54.
     '(eq_refl ivY54) ', '(eq_refl ivY55) ',
     'dk54'),
    ('X64InvokeDec10',
     ['dd60', 'dk60', 'dd61', 'dk61', 'dd62', 'dk62', 'dd63', 'dk63', 'dd64', 'dk64', 'db65', 'dd65', 'dk65'],
     # Mutant at dk60.
     '(eq_refl ivY60) ', '(eq_refl ivY61) ',
     'dk60'),
    ('X64InvokeDec11',
     ['dd66', 'dk66', 'db67', 'dd67', 'dk67', 'dd68', 'dk68', 'db69', 'dd69', 'dk69', 'db70', 'dd70', 'dk70', 'dd71', 'dk71'],
     # Mutant at dk66.
     '(eq_refl ivY66) ', '(eq_refl ivY67) ',
     'dk66'),
    ('X64InvokeDec12',
     ['dd72', 'dk72', 'dd73', 'dk73', 'db74', 'dd74', 'dk74', 'dd75', 'dk75', 'dd76', 'dk76', 'dd77', 'dk77'],
     # Mutant at dk72.
     '(eq_refl ivY72) ', '(eq_refl ivY73) ',
     'dk72'),
    ('X64InvokeDec13',
     ['dd78', 'dk78', 'dd79', 'dk79', 'dd80', 'dk80', 'dd81', 'dk81', 'dd82', 'dk82', 'dd83', 'dk83'],
     # Mutant at dk78.
     '(eq_refl ivY78) ', '(eq_refl ivY79) ',
     'dk78'),
    ('X64PairedLinked',
     ['linked_sizes', 'linked_offsets', 'pl_snd', 'linked'],
     # Mutant at pl_snd.
     '(fun (p : P) (q : Q) => q)', '(fun (p : P) (q : Q) => p)',
     'pl_snd'),
    ('X64InvokeDecPos',
     ['dp0', 'dl0', 'dp1', 'dl1', 'dp2', 'dl2', 'dp3', 'dl3', 'dp4', 'dl4', 'dp5', 'dl5', 'dp6', 'dl6', 'dp7', 'dl7', 'dp8', 'dl8', 'dp9', 'dl9', 'dp10', 'dl10', 'dp11', 'dl11', 'dp12', 'dl12', 'dp13', 'dl13', 'dp14', 'dl14', 'dp15', 'dl15', 'dp16', 'dl16', 'dp17', 'dl17', 'dp18', 'dl18', 'dp19', 'dl19', 'dp20', 'dl20', 'dp21', 'dl21', 'dp22', 'dl22', 'dp23', 'dl23', 'dp24', 'dl24', 'dp25', 'dl25', 'dp26', 'dl26', 'dp27', 'dl27', 'dp28', 'dl28', 'dp29', 'dl29', 'dp30', 'dl30', 'dp31', 'dl31', 'dp32', 'dl32', 'dp33', 'dl33', 'dp34', 'dl34', 'dp35', 'dl35', 'dp36', 'dl36', 'dp37', 'dl37', 'dp38', 'dl38', 'dp39', 'dl39', 'dp40', 'dl40', 'dp41', 'dl41', 'dp42', 'dl42', 'dp43', 'dl43', 'dp44', 'dl44', 'dp45', 'dl45', 'dp46', 'dl46', 'dp47', 'dl47', 'dp48', 'dl48', 'dp49', 'dl49', 'dp50', 'dl50', 'dp51', 'dl51', 'dp52', 'dl52', 'dp53', 'dl53', 'dp54', 'dl54', 'dp55', 'dl55', 'dp56', 'dl56', 'dp57', 'dl57', 'dp58', 'dl58', 'dp59', 'dl59', 'dp60', 'dl60', 'dp61', 'dl61', 'dp62', 'dl62', 'dp63', 'dl63', 'dp64', 'dl64', 'dp65', 'dl65', 'dp66', 'dl66', 'dp67', 'dl67', 'dp68', 'dl68', 'dp69', 'dl69', 'dp70', 'dl70', 'dp71', 'dl71', 'dp72', 'dl72', 'dp73', 'dl73', 'dp74', 'dl74', 'dp75', 'dl75', 'dp76', 'dl76', 'dp77', 'dl77', 'dp78', 'dl78', 'dp79', 'dl79', 'dp80', 'dl80', 'dp81', 'dl81', 'dp82', 'dl82', 'dp83', 'dl83', 'dp84'],
     # Mutant at dp84.
     'dp83 bl83', 'dp82 bl83',
     'dp84'),
    ('S1Spec',
     ['s1_ex_split', 's1_n20', 's1_n20_5', 's1_n20_6', 's1_n20_8', 's1_sc_good', 's1_sc_valid', 's1_sc_inv', 's1_copy_inv', 's1_after_copy', 's1_after_scan', 's1_stage1_spec', 's1_stage1_compiler', 's1_ex_stage1'],
     # Mutant at s1_after_copy.
     'def S1Fin : Nat -> Stmt -> MSt -> Prop := fun (OUT : Nat) (s : Stmt) (m : MSt) => fmAt (smem m) OUT (kaAsm (compile s))', 'def S1Fin : Nat -> Stmt -> MSt -> Prop := fun (OUT : Nat) (s : Stmt) (m : MSt) => fmAt (smem m) (succ OUT) (kaAsm (compile s))',
     's1_after_copy'),
    ('S1Cursors',
     ['s1_mul3_mono', 's1_sz_pos', 's1_wt_pos', 's1_work_length', 's1_cursors', 's1_ex_cursors'],
     # Mutant at s1_wt_pos.
     'theorem s1_wt_pos : forall (it : S1Item), Le one (s1Wt it) :=\n  s1ItemInd (fun (it : S1Item) => Le one (s1Wt it)) (fun (a : Nat) (s : Stmt) => s1_sz_pos s) (fun (a b : Nat) => le_refl one)', 'theorem s1_wt_pos : forall (it : S1Item), Le two (s1Wt it) :=\n  s1ItemInd (fun (it : S1Item) => Le two (s1Wt it)) (fun (a : Nat) (s : Stmt) => s1_sz_pos s) (fun (a b : Nat) => le_refl two)',
     's1_wt_pos'),
    ('S1ResCur',
     ['s1_ser_pos1', 's1_pending', 's1_lt_mono5', 's1_scan_cursors', 's1_lt_add', 's1_cur_at', 's1_cc5', 's1_copy_cursors', 's1_ex_pending', 's1_ex_lt_add', 's1_pow2_up', 's1_pow2_mono', 's1_lean_bounds', 's1_scan_cursors_lean'],
     # Mutant at s1_scan_cursors.
     '(s1_lt_mono5 E W (sregs st three) one l3E decide hw)', '(s1_lt_mono5 E W (sregs st three) six l3E decide hw)',
     's1_scan_cursors'),
    ('FrontSpanGuard',
     ['fg_cmp', 'fg_guard_spec', 'fg_guard_accept', 'fg_checked_accept', 'fg_ex_guard'],
     'def fgCompare : Stmt := sseq (sbasic (isub fgR23 one fgR21))',
     'def fgCompare : Stmt := sseq (sbasic (isub fgR23 two fgR21))',
     'fg_guard_spec'),
    ('S1Layout',
     ['s1_pow2_add', 's1_le_ac', 's1_q4_mul', 's1_mul_le', 's1_asm_len', 's1_lay6', 's1_pk', 's1_one_le_pow2', 's1_lay6_lean', 's1_scale_fits', 's1_layout', 's1_ex_layout_arith'],
     # Mutant at s1_scale_fits.
     '(s1_pow2_mono (succ (add s1E17 (add w8 five))) w64 decide)', '(s1_pow2_mono (succ (add s1E17 (add w8 five))) w16 decide)',
     's1_scale_fits'),
    ('S1Words',
     ['s1_tru', 's1_small', 's1_ws_app', 's1_ws_zeros', 's1_ws1', 's1_ws2', 's1_ws_tmpl', 's1_ws_pick', 's1_stream_cons', 's1_streamed_words', 's1_ws_mem', 's1_serialized_words_b', 's1_serialized_words', 's1_serialized_words_mem', 's1_bytes_of_mem', 's1_fits_of_parse', 's1_ex_words', 's1_ex_stream'],
     # Mutant at s1_ws_tmpl.
     '(s1_ws2 W hW zero four decide decide)', '(s1_ws2 W hW zero three decide decide)',
     's1_ws_tmpl'),
    ('FrontPipeline',
     ['fp_main_exit', 'fp_j_exit', 'fp_main_loop', 'fp_after_copy', 'fp_after_scan', 'fp_stage1_with_length', 'fp_ne', 'fp_at_upd', 'fp_upd_same', 'fp_load_at', 'fp_record', 'fp_pipeline_with_length', 'fp_compile_handler'],
     # Mutant at fp_record.
     'def fpRecordLen : Nat -> Stmt := fun (lenw : Nat) => sseq (sbasic (li five lenw)) (sbasic (st five fmNine))', 'def fpRecordLen : Nat -> Stmt := fun (lenw : Nat) => sseq (sbasic (li five lenw)) (sbasic (st five five))',
     'fp_record'),
    ('S1Image',
     ['s1_s7_s5', 's1_ws_split', 's1_wsa', 's1_len_l', 's1_len_r', 's1_off1', 's1_compiled_words', 's1_small7', 's1_off_lean', 's1_image_words', 's1_image_words_mem', 's1_ex_image'],
     # Mutant at s1_compiled_words.
     '(h7 one decide)', '(h7 eight decide)',
     's1_compiled_words'),
    ('S1Checked',
     ['ck_basic', 'ck_seq', 'ck_ifz_z', 'ck_ifz_nz', 'ck_w_z', 'ck_w_nz', 'checked_eval', 's1_hno', 's1_andl', 's1_andr', 's1_ov_refl', 's1_upd_ov', 's1_upd_le', 's1_ne_hit', 's1_or_hit', 's1_eqn', 's1_ord_w', 's1_ord_same', 'orderedB', 's1_ov_trans', 's1_between', 's1_mid_bounds', 'combine', 'ramp', 's1_mono_pop', 's1_mono_rest', 's1_ex_ramp'],
     # Mutant at orderedB.
     '(andB (notB up) (beq a eight))) (s1NE d s1N9))\n  (fun (d ra', '(andB up (beq a eight))) (s1NE d s1N9))\n  (fun (d ra',
     'orderedB'),
    ('S1Loop',
     ['s1_ib_mk', 's1_le_eqL', 's1_le_eqR', 's1_top_mono', 's1_head_bounds', 's1_pop_bounds', 's1_body_ck', 's1_step_cons', 's1_step_core', 's1_step_checked', 's1_exit_r9', 's1_inv_r9', 's1_loop_main', 'loop_checked', 's1_lx_inv', 's1_ex_loop'],
     # Mutant at s1_pop_bounds.
     'N (le_succ (length S1Item W))', 'N (le_refl (length S1Item W))',
     's1_pop_bounds'),
    ('KAdmissionSpec',
     ['ka_spec'],
     # Mutant at ka_spec.
     '(hc : Eq BR (kaCodeB (kaImgB t b op)) (brok code))', '(hc : Eq BR (kaCodeB (kaImgB t yes op)) (brok code))',
     'ka_spec'),
    ('KAsm',
     ['ka_asm_fence'],
     # Mutant at ka_asm_fence.
     '  (kaW4 five zero zero zero)', '  (kaW4 six zero zero zero)',
     'ka_asm_fence'),
    ('FrontLoadEq',
     ['fp_load_at_eq', 'fp_load_eq_ex'],
     # Mutant at fp_load_at_eq.
     '(kiOvr xs b m) m (fun (a : Nat) => fp_load_at xs b m a h)', '(kiOvr xs b m) mem0 (fun (a : Nat) => fp_load_at xs b m a h)',
     'fp_load_at_eq'),
    ('FrontSpanGuardReject',
     ['fg_ne_of', 'fg_ne_len', 'fg_ne_app', 'fg_guard_reject_ne', 'fg_guard_reject_suffix', 'fg_ext_mk', 'fg_tmpl_ne', 'fg_token_extends', 'fg_tokens_extend', 'fg_tne_of', 'fg_stream', 'fg_end_split', 'fg_reject_tail', 'fg_checked_reject_suffix', 'fg_ex_tne'],
     # Mutant at fg_tokens_extend.
     '(fun (t : fsTok) (r : fsTL) (u : Bit) => yes)', '(fun (t : fsTok) (r : fsTL) (u : Bit) => no)',
     'fg_tokens_extend'),
    ('FrontValidationParse',
     ['fv_fence_suffix', 'fv_reject_fence_suffix', 'fv_rd1_short', 'fv_nums_short', 'fv_reject_short_asm', 'fv_malformed_codes', 'fv_malformed_rejected', 'fv_malformed_stream', 'fv_ex_short', 'fv_ex_fence', 'fv_malformed_compiles'],
     # Mutant at fv_reject_short_asm.
     'fv_nums_short k ts fsBA2 hshort', 'fv_nums_short k ts fsBA1 hshort',
     'fv_reject_short_asm'),
    ('FrontValidation',
     ['fv_rep_end', 'fv_exit', 'fv_front_total_with_end', 'fv_runs_mono', 'fv_front_total', 'fv_at_pre', 'fv_ex_at_pre'],
     # Mutant at fv_ex_at_pre.
     'theorem fv_ex_at_pre : FvAP nil := fv_at_pre nil', 'theorem fv_ex_at_pre : FvAP nil := fv_at_pre (cons zero nil)',
     'fv_ex_at_pre'),
    ('FrontPipelineReject',
     ['fp_reject_suffix', 'fp_pipeline_correct', 'fp_bin', 'fp_runs_bin', 'fp_prefix_agreement', 'fp_reject_trailing', 'fp_ex_trailing'],
     # Mutant at fp_reject_trailing.
     'def fpFF : fsTL := consL fsTok (fsTkw fsKF) fsTnil', 'def fpFF : fsTL := fsTnil',
     'fp_reject_trailing'),
    ('KernelAccept',
     ['kc_and_i', 'kc_and_e', 'kc_nleq_refl', 'accept_iff', 'kc_of_words', 'kc_of_bytes', 'sameBytes', 'kc_ex_little', 'kc_ex_reject'],
     # Mutant at accept_iff.
     '(words : NList) => fsNlEq words (kaAsm', '(words : NList) => fsNlEq (kaAsm (compile (kcall2 KF PO VS))) (kaAsm',
     'accept_iff'),
    ('KernelCompiler',
     ['build', 'isolation', 'kc_iso', 'kc_body', 'kc_goal', 'source_to_isolation', 'kc_ex_goal'],
     # Mutant at build.
     'fp_compile_handler txt inn lenw hlw compiler valid source (kcall2 KF PO VS) parsed', 'fp_compile_handler txt inn lenw hlw compiler valid source (kcall2 KF VS PO) parsed',
     'build'),
    ('S1Build',
     ['bd_start', 'bd_seq', 'build_eval', 's1_before', 's1_mono_push', 's1_three_le', 's1_lo_at', 's1_work_ck', 's1_seed_y', 's1_seed_z', 's1_finish', 's1_sb_eq', 's1_sb_lo', 's1_e20', 's1_ck_after_copy', 's1_gen_after_scan', 's1_gen_stage1', 'stage1_checked', 's1_at_shift', 's1_heap_at', 's1_ex_checked', 's1_ex_build'],
     # Mutant at s1_seed_z.
     '(le_add_r (sregs st2 fmNine) three)', '(le_add_r (sregs st2 fmNine) four)',
     's1_seed_z'),
    ('S1Production',
     ['s1_bin', 's1_prod_run', 's1_lay_asm', 'production', 's1_ex_prod_run'],
     # Mutant at s1_bin.
     '(ki_ovr_at (kaAsm (compile p)) b (smem st))', '(ki_ovr_at (kaAsm (compile p)) zero (smem st))',
     's1_bin'),
    ('S1Handoff',
     ['s1_mod4', 's1_hand', 's1_handoff'],
     # Mutant at s1_hand.
     '(s1AEm (add w64 (add w8 two)))', '(s1AEm (add w64 (add w8 three)))',
     's1_hand'),
    ('S1PipeChecked',
     ['s1_rk', 's1_pc_tail', 's1_pc_runs', 's1_pcq_acc', 's1_lenw_lt', 's1_lenw_mod', 'pipeline_checked', 's1_ex_pc_runs'],
     # Mutant at s1_lenw_mod.
     '(s1_mod4 (ilen (compile s)))', '(s1_mod4 (fsLen (fsSer s)))',
     's1_lenw_mod'),
    ('KPrintCore',
     ['kp_at_sound', 'kp_match_sound', 'kp_admit_sound', 'kp_puts_window', 'kp_putbyte_window', 'kp_scan_len', 'kp_emit_len'],
     # Mutant at kp_scan_len.
     '(kbcons (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 nz)))))))) kbnil)', '(kbcons (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 nz)))))))) (kbcons nz kbnil))',
     'kp_scan_len'),
    ('KDistance',
     ['kd_xor_nz', 'kd_xor_step', 'kd_sh_xor', 'kd_tb_xor', 'kd_gen', 'kd_count_app', 'kd_len_app', 'kd_gen_len', 'kd_mismatches', 'kd_cost', 'kd_count_le', 'kd_fits', 'kd_no_wrap', 'kd_exact_distance'],
     # Mutant at kd_xor_step.
     '(n0 a) (fun (b : N) (s : N) => n0 (r b))', '(n0 a) (fun (b : N) (s : N) => n1 (r b))',
     'kd_xor_step'),
    ('KPrintRun',
     ['kp_enter', 'kp_dbl', 'kp_wrap', 'kp_wrap_small', 'kp_lt_p32', 'kp_beq_nz', 'kp_iter', 'kp_stop', 'kp_loop', 'kp_enter2', 'kp_execute'],
     # Mutant at kp_iter.
     '(natSub (add pc (kpSz (kpEnc kp_call))) kc884)', '(natSub (add pc (kpSz (kpEnc kp_call))) kc57)',
     'kp_iter'),
    ('KPrintFile',
     ['kp_and_i', 'kp_none_some', 'kp_some_inj', 'kp_at_app', 'kp_sz_app', 'kp_look', 'kp_region', 'kp_fetch_at', 'kp_file_step', 'kp_obind_ext', 'kp_file_run'],
     # Mutant at kp_file_step.
     '(add (val kpPageN) (ks_pc s)) (kpEnc op)) (kpAct m s op) (none KpSt)) (kpFetch (ks_pc s))', '(add (val kpPutsN) (ks_pc s)) (kpEnc op)) (kpAct m s op) (none KpSt)) (kpFetch (ks_pc s))',
     'kp_file_step'),
    ('Rv64BPos',
     ['r6B_posG', 'r6B_pos', 'r6_ex_bpos'],
     # Mutant at r6B_posG.
     'r6_pow_mono a (mul r6n11 f)', 'r6_pow_mono a f',
     'r6B_posG'),
    ('S1ScanSafe',
     ['s1ssI', 's1ss_pow', 's1ss_end', 's1ss_w', 's1ss_bounds', 's1ss_lw', 's1ss_u', 's1ss_t0', 's1ss_t1', 's1ss_t2', 's1ss_t3', 's1ss_rq', 's1ss_q', 's1ss_t4', 's1ss_tag', 's1ss_c6', 's1ss_ltE', 's1ssP1', 's1ssP2', 's1ssA5', 's1ssB2', 's1ssC1', 's1ss_hp', 's1ss_hn', 's1ss_front', 's1ss_ha', 's1ss_hb', 's1ss_cases', 's1ss_body', 's1ss_loop', 's1ss_pred_le', 's1ss_pred_lt', 's1ss_ok', 's1ss_step', 's1_scan_safe', 's1ss_ex_small', 's1_ex_scan_safe'],
     # Mutant at s1ss_t0.
     's1ssI truth (s1ssI a5 (s1ssI truth', 's1ssI truth (s1ssI b2 (s1ssI truth',
     's1ss_t0'),
    ('KernelAcceptBin',
     ['kb_dm', 'kb_lit_le', 'kb_get', 'kb_little', 'kb_head', 'kb_words_step', 'kb_words', 'kb_len_step', 'kb_len', 'kb_ref_accept', 'kb_sound', 'kb_cert', 'kb_ex_le', 'kb_ex_lit'],
     # Mutant at kb_lit_le.
     '(fun (j : Nat) (r : Nat -> NList) (w : Nat) => cons (natMod w n256) (r (natDiv w n256))) k', '(fun (j : Nat) (r : Nat -> NList) (w : Nat) => cons (natMod w n256) (r (natMod w n256))) k',
     'kb_lit_le'),
    ('NatKCapstone2',
     ['kc2_le_sub', 'clamp_lt', 'xop_code', 'xop_addr', 'xop_val', 'lookup_straight', 'lookup_cost', 'lookup_mem', 'lookup_r0', 'lookup_r2', 'lookup_r3', 'lookup_r4', 'lookup_r1', 'frz0', 'frz1', 'frzP', 'frzT', 'l2_vs', 'l2_frz', 'l2_kf', 'l2_fr', 'kfr_own', 'kfr_nf', 'kfr_nc', 'i2_k', 'i2_t', 'i2_root', 'i2_tab', 'inv2_frz', 'k2_s1m', 'k2_s1r', 'k2_s1', 'k2_s1o', 'k2_s1f', 'k2_s1c', 'k2_m4', 'k2_r4', 'k2_cur', 'k2_r1', 'k2_kw', 'k2_q', 'k2_fin', 'kcall2_step', 'k2obs_yes', 'k2obs_no', 'k2key_cons', 'k2key', 'obs2_ni', 'k2snd_cons', 'obs2_snd', 'kr2_nil', 'kr2_sys', 'kr2_kev', 'k2_run_sys', 'run_obs2', 'kernel_total2', 'purge_xlate', 'kc2_ni', 'kc2_obs', 'k2_nin', 'tick_kev2', 'k2_ne_lt', 'k2_ne_gt', 'k2_out_lo', 'k2_fi_no', 'k2_frz_no', 'k2_mid', 'k2_low', 'k2_nf_fr', 'k2_nf_cur', 'k2_own_lo', 'k2_fi_lt', 'k2_frz_own', 'k2_kfr', 'kc2_lay', 'kc2_ni_inst', 'kc2_tick'],
     # Mutant at lookup_r3.
     '(sseq (sasm inil) (sbasic (li kcSCR CUR)))', '(sseq (sasm inil) (sbasic (li kcSCR one)))',
     'lookup_r3'),
    ('S1CopySafe',
     ['s1cs_lt', 's1cs_sh', 's1cs_lt_f', 's1cs_body', 's1cs_run', 's1cs_r3', 's1cs_lo', 's1cs_nz', 's1cs_wrap', 's1cs_succ', 's1_copy_safe_k', 's1_copy_safe', 's1cs_seq', 's1cs_enc', 's1cs_pb', 's1_cbasic_safe_e', 's1_cbasic_safe', 's1cs_m', 's1cs_qe', 's1cs_pa', 's1cs_m4', 's1cs_sh2', 's1cs_ka', 's1_casm_safe_e', 's1_casm_safe', 's1_ex_copy_safe', 's1_ex_cbasic_safe'],
     # Mutant at s1cs_body.
     's1ssI (s1ssI lo1 lt1) (s1ssI (s1ssI lo9 lt9)', 's1ssI (s1ssI lo9 lt9) (s1ssI (s1ssI lo1 lt1)',
     's1cs_body'),
    ('KPrintSafe',
     ['suf_refl', 'suf_cons', 'suf_trans', 'suf_mem', 'sr_some', 'sr_none', 'sr_guard', 'sr_pick', 'sr_bind', 'kp_act_suf', 'kp_step_suf', 'kp_bind_some', 'kp_run_suf', 'kp_split', 'kp_rds_mem', 'kp_observed', 'kp_res_reads', 'kp_prefix_safe'],
     # Mutant at kp_prefix_safe.
     'Mem Nat a (ks_reads u) -> And (Le di a)', 'Mem Nat a (ks_reads u) -> And (Le (succ di) a)',
     'kp_prefix_safe'),
    ('X64GuestBody',
     ['gb_mksh', 'gb_fx_refl', 'gb_fx_trans', 'gb_notb', 'gb_andl', 'gb_andr', 'gb_beqb', 'gb_bit_ne', 'gb_set', 'gb_sh_no', 'gb_vno', 'gb_r', 'gb_cf', 'gb_zf', 'gb_m', 'gb_cpl', 'gb_cs', 'gb_lea_v', 'gb_wsub_p', 'gb_wsub', 'gb_xle', 'gb_pick', 'gb_movr_v', 'gb_absurd', 'gb_commute', 'gb_block', 'gb_trans', 'gb_load', 'gb_hq1', 'gb_hq18', 'gb_set2', 'gb_ld_x', 'gb_addr', 'gb_aval', 'gb_ld_sh', 'gb_dl_r', 'gb_shr_ext', 'gb_ld_rel', 'gb_ld_core', 'gb_ld'],
     # Mutant at gb_block.
     '(fun (p : Holds yes) (x y : XSt) (h : GbSh k M x y) => @and_intro (GbSh k M x y) (GbFx x x) h (gb_fx_refl x))', '(fun (p : Holds yes) (x y : XSt) (h : GbSh k M x y) => @and_intro (GbSh k M x y) (GbFx x x) h (gb_fx_refl y))',
     'gb_block'),
    ('S1StageSafe',
     ['s1si_det', 's1si_le', 's1si_lo', 's1si_seed', 's1_seed_safe', 's1si_prep', 's1si_r1', 's1si_h3', 's1si_copy', 's1si_cspec', 's1_scratch', 's1si_d1', 's1si_cb', 's1si_sb', 's1si_cbe', 's1si_size', 's1si_lo9', 's1si_seedb', 's1si_tail', 's1si_mid', 's1si_pre', 's1si_post', 's1si_r0', 's1si_in0', 's1si_lo0', 's1si_safe', 'stage1_safe', 's1_ex_seed_safe', 's1si_at_off', 's1si_l6', 's1si_me', 's1si_ex_end', 's1si_ex_lo', 's1_ex_scratch'],
     # Mutant at s1si_seed.
     '(s1si_le E (sregs x fmNine) three decide h))\n       (s1ss_lw', '(s1si_le E (sregs x fmNine) two decide h))\n       (s1ss_lw',
     's1si_seed'),
    ('KPrintCost',
     ['kq_pk_inj', 'kq_dist', 'kq_dec', 'kq_yes_no', 'kq_beq_ne', 'kq_not_mem', 'kq_ne_succ_add', 'kq_ne_lt', 'kq_short_cons', 'kq_short', 'kq_take_len', 'kq_must', 'kq_len_app', 'kq_ne_succ', 'kq_long', 'kq_one_more', 'kq_drop_lt', 'kq_mem_pos', 'kq_keep', 'kq_count', 'kp_lower', 'kq_head', 'kq_depends', 'kq_exact', 'kq_room', 'kq_reference'],
     # Mutant at kp_lower.
     '(room : Lt (succ (add p (kpLen xs))) (pow2 kc64)) : Le (succ (kpLen xs)) (length Nat (reads m))', '(room : Lt (succ (add p (kpLen xs))) (pow2 kc64)) : Le (succ (succ (kpLen xs))) (length Nat (reads m))',
     'kp_lower'),
    ('KPrintLinked',
     ['kl_app_nil', 'kl_rev_f', 'kl_rev_pkt', 'kl_rds_len', 'kl_post', 'kp_linked'],
     # Mutant at kp_linked.
     '(kp_file_run b ha m j (klStart bp ax cx di zf back saved ptr ch link))', '(kp_file_run b ha m (succ j) (klStart bp ax cx di zf back saved ptr ch link))',
     'kp_linked'),
    ('KernelAcceptBinEq',
     ['kb_u', 'kb_le_lit_step', 'kb_le_lit', 'kb_lit_little', 'kb_off', 'kb_words_shift', 'kb_take', 'kb_all_app', 'kb_chunk', 'kb_chunks', 'kb_complete', 'kb_equiv', 'kb_ex_all', 'kb_ex_chunk'],
     # Mutant at kb_le_lit_step.
     '(fun (h : Nat) (t : NList) (r : Bit) => andB (leb (succ h) n256) r)', '(fun (h : Nat) (t : NList) (r : Bit) => andB (leb h n256) r)',
     'kb_le_lit_step'),
    ('KernelProbe',
     ['kp_ceq', 'kp_all', 'kp_chk', 'kp_valid', 'kp_run', 'kp_det', 'kp_ex_ceq', 'kp_ex_case', 'kp_ex_reject'],
     # Mutant at kp_all.
     '(pick Nat (andB ok (notB (beq (scOpCode o) one))) kpN77 zero)', '(pick Nat (andB ok (notB (beq (scOpCode o) one))) kpN42 zero)',
     'kp_all'),
    ('S1ControlSafe',
     ['s1ct_lo', 's1ct_le', 's1ct_push', 's1_push_ok', 's1ct_emit', 's1ct_hdr', 's1ct_br', 's1ct_while_split', 's1ct_wrest', 's1ct_ifz_split', 's1ct_irest', 's1ct_save', 's1ct_first', 's1ct_wlen', 's1ct_keep', 's1ct_r2', 's1ct_h8', 's1ct_h9', 's1_cwhile_safe', 's1ct_ats', 's1ct_ilen', 's1ct_r1', 's1ct_mem', 's1ct_h1', 's1ct_hm', 's1ct_v1', 's1ct_v8', 's1ct_v9', 's1ct_v15', 's1ct_vm', 's1ct_ifz2', 's1ct_room', 's1_cifz_safe', 's1_ex_push_ok', 's1_ex_cwhile_safe', 's1_ex_cifz_safe'],
     # Mutant at s1_cwhile_safe.
     '(s1ct_h8 x (fun (z : Nat) => Le fslLo z) spBase))\n              (s1ct_keep (fmRun s1Hdr x) t a post eight', '(s1ct_h8 x (fun (z : Nat) => Le fslLo z) dstBase))\n              (s1ct_keep (fmRun s1Hdr x) t a post eight',
     's1_cwhile_safe'),
    ('KPrintSites',
     ['ks_opt_eq', 'ks_nz', 'ks_below', 'ks_end_lt', 'ks_room', 'ks_literal', 'kp_checked'],
     # Mutant at ks_literal.
     '(maps p hlo hi)', '(maps p hlo (le_succ p))',
     'ks_literal'),
    ('S1DispatchSafe',
     ['s1ds_seq_split', 's1ds_p0', 's1ds_rest', 's1ds_p1', 's1ds_p8', 's1ds_p11', 's1ds_pm', 's1ds_room', 's1_cseq_safe', 's1ds_comp_split', 's1ds_nz', 's1ds_tu', 's1ds_tv', 's1ds_tw', 's1ds_ty', 's1ds_e0', 's1ds_e1', 's1ds_e2', 's1ds_e3', 's1ds_kU11', 's1ds_kU9', 's1ds_kU8', 's1ds_kUm', 's1ds_kV11', 's1ds_kV9', 's1ds_kV8', 's1ds_kVm', 's1ds_kW11', 's1ds_kW9', 's1ds_kW8', 's1ds_kWm', 's1ds_kY11', 's1ds_kY9', 's1ds_kY8', 's1ds_kYm', 's1ds_size', 's1ds_emit', 's1ds_ld', 's1ds_cb', 's1ds_cs', 's1ds_ci', 's1ds_cw', 's1ds_ca', 's1_ccomp_safe', 's1_ex_cseq_safe', 's1_ex_ccomp_safe'],
     # Mutant at s1ds_ca.
     '(s1ds_nz one (s1dsW x) (s1ds_tw x four tg))', '(s1ds_nz two (s1dsW x) (s1ds_tw x four tg))',
     's1ds_ca'),
    ('ScrubModel',
     ['sc_pick_t', 'sact_halted', 'srun_add'],
     # Mutant at sact_halted.
     '  pick ScOS (scOutSome (sOut s)) osnone\n', '  pick ScOS (scOutSome (sOut s)) (ossome s)\n',
     'sact_halted'),
    ('X64GuestFollow',
     ['gb_code_lit', 'gb_code_ok', 'gb_low_ok', 'gb_hb', 'gb_err_ok', 'gb_cls_ld', 'gb_cls_li', 'gb_h3', 'gb_cls', 'gb_get', 'gb_fetch_ok', 'gb_tst', 'gb_dc_keep', 'gb_dkeep', 'gb_gpx', 'gb_seqL', 'gb_hb_ld', 'gb_hb_pl', 'gb_HB', 'gb_HZ', 'gb_follow'],
     # Mutant at gb_code_lit.
     '  (fun (rd ra : Nat) => andB (beq rd u18) (beq ra one))\n  (fun (ra rs : Nat) => no) no', '  (fun (rd ra : Nat) => andB (beq rd u18) (beq ra two))\n  (fun (ra rs : Nat) => no) no',
     'gb_code_lit'),
    ('KPrintMemory',
     ['ow_in_live', 'ow_in_token', 'ow_in_read', 'ow_in_limit', 'ow_start', 'ow_stop', 'ow_mapped', 'ow_st_live', 'ow_st_token', 'ow_st_read', 'ow_st_write', 'ow_st_limit', 'ow_st_size', 'ow_aligned', 'ow_distinct', 'ow_disjoint', 'ow_intro', 'km_lt08', 'km_room', 'km_write_ok', 'km_read_ok', 'km_lt1', 'km_byte_ok', 'km_g_const', 'km_g_guard', 'km_g_pick', 'km_g_bind', 'km_acc', 'km_below_yes', 'km_b_8_8', 'km_b_32_8', 'km_b_24_8', 'km_b_24_16', 'km_case_pushBP', 'km_case_setBP', 'km_case_reserve', 'km_case_saveDI', 'km_case_saveAX', 'km_case_getPtr', 'km_case_byteAtAX', 'km_case_saveCh', 'km_case_getCh', 'km_case_argCh', 'km_case_setCX', 'km_case_zeroAX', 'km_case_cmp', 'km_case_je', 'km_case_call', 'km_case_setAL', 'km_case_out', 'km_case_clear', 'km_case_movDI', 'km_case_add', 'km_case_jmp', 'km_case_leave', 'km_case_ret', 'km_single_all'],
     # Mutant at km_g_const.
     '(k : KmKnown m p n t) => x', '(k : KmKnown m p n t) => e',
     'km_g_const'),
    ('S1WorkSafe',
     ['s1ws_pop', 's1_pop_ok', 's1ws_jmp', 's1_jump_ok', 's1ws_p12', 's1ws_p11', 's1ws_p8', 's1ws_p9', 's1ws_pm', 's1ws_dest', 's1ws_tot', 's1ws_k', 's1ws_fin', 's1ws_popok', 's1ws_comp', 's1ws_jmpc', 's1ws_cons', 's1_active', 's1ws_exit9', 's1ws_exit', 's1ws_room', 's1ws_step', 's1ws_ind', 's1_work_safe', 's1_work_safe_at', 's1ws_ex_lo', 's1_ex_work_safe', 's1_ex_pop_ok', 's1_ex_jump_ok'],
     # Mutant at s1ws_jmpc.
     '(s1ws_p12 s (fun (z : Nat) => Eq Nat z one)', '(s1ws_p11 s (fun (z : Nat) => Eq Nat z one)',
     's1ws_jmpc'),
    ('ScrubDecode',
     ['sd_jne', 'sd_zero', 'sd_store', 'sd_back', 'sd_xor'],
     # Mutant at sd_jne.
     '(ojne v) six))))', '(ojne v) five))))',
     'sd_jne'),
    ('ScrubRep',
     ['sc_pick_f', 'sc_pick_y', 'stos_step', 'scas_step', 'sc_holds_eq', 'sc_xle_top', 'sc_and4', 'guard_yes', 'si_a', 'si_b', 'si_c', 'si_d', 'si_e', 'si_f', 'si_g', 'si_h', 'si_i', 'si_k', 'si_mk', 'sc_bit_no', 'sc_neq_no', 'sn_r1', 'sn_r7', 'sn_keep', 'sn_v1', 'sn_v7', 'sn_pc_mid', 'sn_pc_last', 'si_step', 'sc_le_eq', 'sc_lt_of', 'sc_r0_ne1', 'sc_r0_ne7', 'stos_ok', 'stos_loop'],
     # Mutant at stos_loop.
     'OsHas (scRun f rd (succ n) s) (ScFin (nadd pcx (ofU three)) s0 K E (add j (succ n)))', 'OsHas (scRun f rd (succ n) s) (ScFin (nadd pcx (ofU three)) s0 K E (add j n))',
     'stos_loop'),
    ('ScrubScan',
     ['ci_a', 'ci_c', 'ci_d', 'ci_e', 'ci_f', 'ci_g', 'ci_h', 'ci_i', 'ci_k', 'ci_mk', 'cn_zf', 'cn_pcb', 'cn_pc_mid', 'cn_pc_last', 'ci_step', 'scan_ok', 'scan_read', 'scan_loop'],
     # Mutant at scan_loop.
     'Eq Nat (val (sR t scR1)) zero -> Eq Bit (sZf t) yes -> R) -> R', 'Eq Nat (val (sR t scR1)) zero -> Eq Bit (sZf t) no -> R) -> R',
     'scan_loop'),
    ('S1GuardSafe',
     ['s1gs_u1', 's1gs_um', 's1gs_b3', 's1gs_lt', 's1gs_prep', 's1gs_cmp', 's1gs_cmp0', 's1gs_pr', 's1gs_f21', 's1gs_fin', 's1gs_run', 's1gs_post', 's1_guard_safe', 's1_ex_guard_safe'],
     # Mutant at s1gs_post.
     '(s1gs_f21 inn s a (@and_right', '(s1gs_f21 inn s s (@and_right',
     's1gs_post'),
    ('S1StageOutputSafe',
     ['s1so_x', 's1so_k', 's1so_slack', 's1_stack_slack_b', 's1_stack_slack', 's1so_x2', 's1so_in_out', 's1so_lenw_lo', 's1so_lenw_hi', 's1so_recg', 's1so_rec', 's1so_out', 's1_stage_output_b', 's1_stage_output', 's1_ex_stage_output'],
     # Mutant at s1so_slack.
     '(s1AEm (add (add w64 w8) six))', '(s1AEm (add (add w64 w8) seven))',
     's1so_slack'),
    ('ScrubWin',
     ['sw_stos_11e032', 'sw_stos_11e03f', 'sw_stos_11e04c', 'sw_scas_11e059', 'sw_scas_11e068', 'sw_scas_11e077'],
     # Mutant at sw_stos_11e032.
     'theorem sw_stos_11e032 (st : Bytes) : Eq ScDec (scFetchW st (n0 (n1 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 (n0 (n0 (n0 (n1 nz)))))))))))))))))))))) (odsome ostos three)', 'theorem sw_stos_11e032 (st : Bytes) : Eq ScDec (scFetchW st (n0 (n1 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 (n0 (n0 (n0 (n1 nz)))))))))))))))))))))) (odsome oscas three)',
     'sw_stos_11e032'),
    ('ArchPairedBlock',
     ['pi_all_mem', 'pi_match_sound', 'pi_m0', 'pi_ms', 'pb_reg', 'pb_regBR', 'pb_inst'],
     # Mutant at pi_match_sound.
     'andB (notB (beq (kbsize bytes) zero)) (andB (leb', 'andB yes (andB (leb',
     'pi_match_sound'),
    ('ArchPairedAbi',
     ['pe_inst'],
     # Mutant at pe_inst.
     'pe_enc (fnCode (trL C) nz)', 'pe_enc (fnCode (trL C) (n1 nz))',
     'pe_inst'),
    ('ArchPairedEmit',
     ['pe_emit_d', 'pe_emit_i', 'pe_emit_r', 'pe_emit_a', 'pe_inst_a'],
     # Mutant at pe_emit_d.
     'pe_emitF pe_emitI pe_emitF', 'pe_emitI pe_emitI pe_emitF',
     'pe_emit_d'),
    ('ArchPairedRegD',
     ['pr_natD', 'pr_exactD', 'pr_regD'],
     # Mutant at pr_exactD.
     'theorem pr_exactD : Eq BR (pe_emitF (compile bd_dispatch))', 'theorem pr_exactD : Eq BR (pe_emitI (compile bd_dispatch))',
     'pr_exactD'),
    ('ArchPairedRegR',
     ['pr_natR', 'pr_exactR', 'pr_regR'],
     # Mutant at pr_exactR.
     'theorem pr_exactR : Eq BR (pe_emitF (compile scrub))', 'theorem pr_exactR : Eq BR (pe_emitI (compile scrub))',
     'pr_exactR'),
    ('KPrintMemoryUse',
     ['kmu_bind_some', 'kmu_bind_assoc', 'kmu_chain', 'kmu_step_act', 'km_every_attempt', 'km_installed_safe', 'kmu_rev_cons', 'kmu_rds', 'kmu_res_reads', 'kmu_post', 'km_safe_replacement'],
     # Mutant at kmu_bind_some.
     '(eq_refl (none KpSt)) (fun (t : KpSt) => eq_refl (some KpSt t)) o', '(eq_refl (none KpSt)) (fun (t : KpSt) => eq_refl (none KpSt)) o',
     'kmu_bind_some'),
    ('KPrintMemoryProbe',
     ['kmu_lt5', 'kmu_fa', 'kmu_fb', 'kmu_fc', 'kmu_att_intro', 'km_first_attempt', 'km_first_none', 'km_first_probe', 'kmu_lt01', 'kmu_init', 'kmu_vb', 'kmu_not_valid', 'km_invalid_first', 'kmu_sv', 'kmu_re_s', 'kmu_s_top', 'kmu_al1', 'kmu_alN', 'kmu_al2', 'kmu_al3', 'kmu_8', 'kmu_s_al', 'kmu_1_2', 'km_grant_exists'],
     # Mutant at kmu_8.
     'theorem kmu_8 : Eq Nat (pow2 kc3) kc8 := eq_refl kc8', 'theorem kmu_8 : Eq Nat (pow2 kc3) kc8 := eq_refl kc3',
     'kmu_8'),
    ('SysCodegen',
     ['sc_emit_ok', 'sc_block_ok', 'sc_bind_ok', 'sc_seq_ok', 'sc_branch_ok', 'sc_loop_ok', 'sc_of_emits', 'sc_codegen_emits', 'sc_codegen_run', 'sc_codegen_gen', 'sc_codegen_spec', 'sc_codegen_image', 'sc_codegen_fixpoint', 'sc_ex_gen'],
     # Mutant at sc_codegen_emits.
     '(scLi four seven)', '(scLi four six)',
     'sc_codegen_emits'),
    ('X64GuestWin',
     ['gw_le', 'gw_cmul', 'gw_j8', 'gw_yb', 'gw_c1', 'gw_c2', 'ge_or_s', 'ge_or_l', 'ge_or_r', 'ge_lts', 'ge_any_ex', 'ge_any_in', 'ge_eP', 'ge_va', 'ge_vj', 'ge_ltk', 'ge_olt', 'ge_dm', 'ge_dm0', 'ge_lowk', 'ge_k12', 'ge_vpn', 'ge_mod', 'ge_xle', 'ge_trans', 'ge_mono', 'ge_win', 'ge_data'],
     # Mutant at ge_data.
     'Eq Nat (val p) (add (add (dataPA t) u24) (mul u8 j)) -> Eq Nat (val (mmem (xm x) p)) (W j)', 'Eq Nat (val p) (add (add (dataPA t) u16) (mul u8 j)) -> Eq Nat (val (mmem (xm x) p)) (W j)',
     'ge_data'),
    ('X64GuestRun',
     ['ge_rel', 'gr_body'],
     # Mutant at gr_body.
     '(hL : Le (kiLen q) (val kb256))', '(hL : Lt (val kb256) (kiLen q))',
     'gr_body'),
    ('ArchPairedRegI',
     ['pr_encI', 'pr_lowI', 'pr_exactI', 'pr_regI'],
     # Mutant at pr_regI.
     'invokeBytes off b pr_exactI h', 'invokeBytes b off pr_exactI h',
     'pr_regI'),
    ('ArchPairedRegA',
     ['pr_exactA', 'pr_regA'],
     # Mutant at pr_regA.
     '(pr_exactA t b op) h', '(pr_exactA t b op) img',
     'pr_regA'),
    ('KPrintCaller',
     ['kc_bd_first', 'kc_bd_next', 'kc_some_inj', 'kc_none_some', 'kc_pick_or', 'kc_bind_some', 'kc_guard_some', 'kc_nil_mem', 'kc_scanned', 'kc_nat_dec', 'kc_graph_entry', 'kc_graph_boundary', 'kc_obeq', 'kc_graph_instruction'],
     # Mutant at kc_bd_next.
     '=> st q i (h P p0 st) d w0 ws', '=> st q i (h P p0 st) d w0 w0',
     'kc_bd_next'),
    ('NativeCompiler',
     ['nc_ex_operands', 'nc_ex_chunks'],
     # Mutant at nc_ex_operands.
     'five (ncNth two (kaEnc i))', 'five (ncNth three (kaEnc i))',
     'nc_ex_operands'),
    ('NativeLiteral',
     ['nl_ex_digit_code', 'nl_ex_digit_run'],
     # Mutant at nl_ex_digit_code.
     '(nlImm eight nc4095) (scSub six eight six)', '(nlImm eight nc4095) (scSub six six eight)',
     'nl_ex_digit_code'),
    ('NativeBranch',
     ['nb_ex_pos'],
     # Mutant at nb_ex_pos.
     '(pick Nat (beq b fmNine) seven', '(pick Nat (beq b fmNine) eight',
     'nb_ex_pos'),
    ('NativePass', ['np_ex_loop_code', 'npl_cg2', 'npl_dist', 'npl_add2', 'npl_fin', 'npl_lo', 'npl_le_sub', 'npl_m', 'npl_km', 'npl_layout', 'np_layout_inst', 'np_layout'], # Mutant at npl_layout.
     '  (And (Lt (add T (npMLin u X)) (natSub (add T I) one))', '  (And (Lt (add T (npMLin u X)) (natSub T one))', 'npl_layout'),
    ('KPrintFlow', ['kf_reach_first', 'kf_reach_next', 'kf_sub_cons', 'kf_sub_cons2', 'kf_sub_nil', 'kf_sim', 'kf_sim_ax', 'kf_sim_di', 'kf_sim_sl', 'kf_unknown', 'kf_was_later', 'kf_was_copy', 'kf_sim_start', 'kf_slots_later', 'kf_sim_later', 'kf_sim_set', 'kf_sim_read', 'kf_sim_get', 'kf_bit_split', 'kf_lookup_filter', 'kf_lookup_replace', 'kf_lookup_forget', 'kf_save_slots', 'kf_sim_saveL', 'kf_sim_aboveL', 'kf_map_none', 'kf_forget_ok', 'kf_ow_keep', 'kf_sim_storeL', 'kf_sim_stepL', 'kf_sim_step'], # Mutant at kf_sim_read.
     '(kf_sim_ax h a s p) (kf_sim_di h a s p) (kf_unknown h n)', '(kf_sim_di h a s p) (kf_sim_ax h a s p) (kf_unknown h n)', 'kf_sim_read'),
    ('KPrintReach', ['kr_cong2', 'kr_and', 'kr_and1', 'kr_and2', 'kr_nat_sound', 'kr_opt_sound', 'kr_list_sound', 'kr_pair_sound', 'kr_reg_dc', 'kr_act_dc', 'kr_act_sound', 'kr_ev_sound', 'kr_tr_sound', 'kr_org_sound', 'kr_tag_sound', 'kr_sl_sound', 'kr_marks_sound', 'kr_node_sound', 'kr_insn_sound', 'kr_elem_mem', 'kr_any', 'kr_all', 'kr_slot_sound', 'kr_filter_some', 'kr_verified', 'kr_some_ex', 'kr_oany_ex', 'kr_verified_body', 'kr_checked_row', 'kr_advance', 'kr_simulate', 'kr_inside', 'kr_lookup_some', 'kr_ready', 'kr_delivered', 'kr_holds_eq', 'kr_pick_yes', 'kr_every_call', 'kr_realized_eq', 'kr_children', 'kr_walk_nil', 'kr_walk_sound', 'kr_every_row'], # Mutant at kr_reg_dc.
     '(eq_refl kc_ax) (eq_refl kc_di) (eq_refl kc_other)', '(eq_refl kc_ax) (eq_refl kc_other) (eq_refl kc_di)', 'kr_reg_dc'),
    ('SysCanonicalSys', ['ct_emits', 'ct_free', 'ct_frame_upd', 'ct_run', 'ct_record_eval_v', 'ct_record_good', 'ct_record_eval', 'ct_check_gen', 'ct_check_emits', 'ct_check_free', 'ct_code_run', 'ct_check_run', 'ct_check_spec', 'ct_ex_accept', 'ct_ex_reject'], # Mutant at ct_record_eval_v.
     '(ctLe ctR17 fmNine (ctLe nc20 two ctOk ctBad) ctBad)', '(ctLe ctR17 fmNine (ctLe nc20 one ctOk ctBad) ctBad)', 'ct_record_eval_v'),
    ('ValidationSysProg', ['vs_emitword_ok', 'vs_emitwords_ok', 'vs_keyword_ok', 'vs_eqtest_ok', 'vs_keywords_ok', 'vs_numeral_ok', 'vs_flush_ok', 'vs_digit_ok', 'vs_digtest_ok', 'vs_character_ok', 'vs_init_ok', 'vs_loop_ok', 'vs_frontend_code', 'vs_frontend_gen', 'vs_frontend_correct', 'vs_frontend_image', 'vs_frontend_total', 'vs_ex_gen'], # Mutant at vs_digtest_ok.
     '(scLi ten fsN57)', '(scLi ten fsN48)', 'vs_digtest_ok'),
    ('ScrubStore', ['sc_lt64', 'sc_ltE', 'ssgo15', 'ssgo14', 'ssgo13', 'ssgo12', 'ssgo11', 'ssgo10', 'ssgo9', 'ssgo8', 'ssgo7', 'ssgo6', 'ssgo5', 'ssgo4', 'ssgo3', 'ssgo2', 'ssgo1', 'ssgo0', 'sago5', 'sago4', 'sago3', 'sago2', 'sago1', 'sago0', 'sa_fuel', 'sbgo4', 'sbgo3', 'sbgo2', 'sbgo1', 'sbgo0', 'sb_fuel', 'scgo2', 'scgo1', 'scgo0', 'sc_fuel'], # Mutant at sa_fuel.
     'theorem sa_fuel : Eq Nat safuel0 (val (n1 (n0 (n0', 'theorem sa_fuel : Eq Nat safuel0 (val (n0 (n1 (n0', 'sa_fuel'),
    ('ScrubGoV', ['gv_add', 'gv_add2', 'gv_hf', 'gv_mov', 'gv_cli', 'gv_cld', 'gv_zero', 'gv_store', 'gv_jmp', 'gv_jne_y', 'gv_jne_n', 'gv_cmp', 'gv_stos', 'sw_win_resp', 'sw_resp', 'sw_fr', 'gv_done', 'go_scan', 'gv_scan', 'go_copy', 'go_out', 'gv_out', 'gv_copy', 'sc_stop'], # Mutant at gv_add.
     '(h : Holds (neq (nadd pc d) pc2)) : Eq Nat (val (nadd p0 d))', '(h : Holds (neq (nadd pc d) pc)) : Eq Nat (val (nadd p0 d))', 'gv_add'),
    ('KPrintFrame', ['fr_live', 'fr_token', 'fr_read', 'fr_write', 'fr_floor', 'fr_below', 'fr_above', 'fr_ceiling', 'fr_aligned', 'fr_intro', 'kfr_le_sub', 'kfr_bin_le', 'kfr_top_stack', 'kfr_top64', 'kfr_top', 'kfr_limit', 'kfr_mid', 'kfr_valid', 'kfr_base', 'kfr_read_ok', 'kfr_write_ok', 'kfr_depth_al', 'kfr_bp', 'kfr_sub_al', 'kfr_slot_hi', 'kfr_slot_mod', 'kfr_slot_range', 'kfr_header_write', 'kfr_eight', 'kfr_return_write', 'kfr_one', 'kfr_load_case', 'kfr_save_case', 'kfr_finish_case', 'kfr_none_case', 'kfr_attempt_case', 'kfr_every_stack_attempt', 'kfr_gap', 'kfr_sep', 'kfr_slots_disjoint'], # Mutant at kfr_gap.
     '(add_comm j (natSub k j)) ek', '(add_comm (natSub k j) j) ek', 'kfr_gap'),
    ('ScrubSym', ['sd_a', 'sd_b', 'sd_c', 'sd_d', 'sd_e', 'sd_f', 'sd_h', 'sd_i', 'sd_mk', 'go_step', 'sd_sstep', 'rv_put', 'go_mov', 'go_cli', 'go_cld', 'go_zero', 'go_store', 'go_jmp', 'go_jne_y', 'go_jne_n', 'go_cmp', 'os_bind', 'not_holds_no', 'mdel_1', 'mdel_7', 'mdel_m', 'go_stos'], # Mutant at go_stos.
     '    Go f rd (add k (succ nn)) pc g m', '    Go f rd (add k nn) pc g m', 'go_stos'),
    ('NativeFormat', ['nf_ms', 'nf_step', 'nf_u3', 'nf_u4', 'nf_tail', 'nf_rtype_arith', 'nf_itype_arith', 'nf_itype_arith_int', 'nf_rev4', 'nf_reg_lt', 'nf_lt_rev', 'nf_rev3', 'nf_lt_o33', 'nf_lt_o13', 'nf_lt0_5', 'nf_lt0_3', 'nf_lt0_7', 'nf_zero2', 'nf_r_zero', 'nf_comm3', 'nf_add_word', 'nf_zero2b', 'nf_p11_le', 'nf_li_word', 'nf_ex_add', 'nf_ex_li'], # Mutant at nf_reg_lt.
     'def nf26 : Nat := add c20 six', 'def nf26 : Nat := add c20 seven', 'nf_reg_lt'),
    ('ScrubTail', ['szgo29', 'szgo28', 'szgo27', 'szgo26', 'szgo25', 'szgo24', 'szgo23', 'szgo22', 'szgo21', 'szgo20', 'szgo19', 'szgo18', 'szgo17', 'szgo16', 'szgo15', 'szgo14', 'szgo13', 'szgo12', 'szgo11', 'szgo10', 'szgo9', 'szgo8', 'szgo7', 'szgo6', 'szgo5', 'szgo4', 'szgo3', 'szgo2', 'szgo1', 'szgo0', 'sz_fuel', 'sa_scrub', 'sa_total', 'sa_status', 'sa_regs', 'sa_halt', 'sb_scrub', 'sb_total', 'sb_status', 'sb_regs', 'sb_halt', 'sc_scrub', 'sc_total', 'sc_status', 'sc_regs', 'sc_halt'], # Mutant at sa_status.
     '(val (n0 (n0 (n0 (n0 (n1 nz)))))) := eq_refl', '(val (n1 (n0 (n0 (n0 (n1 nz)))))) := eq_refl', 'sa_status'),
    ('KPrintFrameUse', ['nm_live', 'nm_token', 'nm_read', 'nm_start', 'nm_stop', 'nm_separate', 'nm_distinct', 'nm_maps', 'nm_initialized', 'nm_intro', 'kfr_forty', 'kfr_window_end', 'kfr_sp_lim', 'kfr_lo', 'kfr_hi', 'kfr_specialize', 'kfr_print_at', 'kfr_installed_safe', 'kfr_edge', 'kfr_next', 'kfr_boundary', 'kfr_after', 'kfr_resume', 'kfr_vadd', 'kfr_vle', 'kfr_named', 'kfr_depth_le', 'kfr_sp_al', 'kfr_has_frame', 'kfr_row_safe'], # Mutant at kfr_row_safe.
     '(eq_refl kr5) zero no)', '(eq_refl kr4) zero no)', 'kfr_row_safe'),
    ('Rv64Boot', ['rb_ex_zeros', 'rb_ex_len'], # Mutant at rb_ex_len.
     'def rbStrMepc : NList := (cons (rbX (cons rbH2 (cons rbH0 nil))) ', 'def rbStrMepc : NList := (', 'rb_ex_len'),
    ('NativeElf', ['ne_uart_ix', 'ne_ex_split', 'ne_ex_drop'], # Mutant at ne_ex_split.
     '(succ (fst Nat Nat p)))', '(fst Nat Nat p))', 'ne_ex_split'),
    ('KPrintImgN', ['kb_getn', 'kt_ev_cons', 'kt_split', 'kt_get'], # Mutant at kt_ev_cons.
     '(succ_add j j)', '(succ_add j zero)', 'kt_ev_cons'),
    ('KPrintBinLe', ['kb_rc_pp', 'kb_rc_px', 'kb_rc_pc', 'kb_rc_sa', 'kb_rc_tt', 'kb_rc_t2s', 'kb_rc_t23', 'kb_rc_t2', 'kb_rc_t3', 'kb_rc_ts', 'kb_rc_t5', 'kb_rc_z', 'kb_rc_ee', 'kb_rc_eo', 'kb_rc_oe', 'kb_rc_lc', 'kb_leb'], # Mutant at kb_leb.
     '(kb_rc_lc a b yes))', '(kb_rc_lc a b no))', 'kb_leb'),
    ('ScrubFault1', ['f1go25', 'f1go24', 'f1go23', 'f1go22', 'f1go21', 'f1go20', 'f1go19', 'f1go18', 'f1go17', 'f1go16', 'f1go15', 'f1go14', 'f1go13', 'f1go12', 'f1go11', 'f1go10', 'f1go9', 'f1go8', 'f1go7', 'f1go6', 'f1go5', 'f1go4', 'f1go3', 'f1go2', 'f1go1', 'f1go0', 'f1_fuel', 'f1_scrub', 'f1_status', 'f1_regs', 'f1_halt'], # Mutant at f1_status.
     '(val (n0 (n1 (n0 (n0 (n1 nz)))))) := eq_refl', '(val (n1 (n1 (n0 (n0 (n1 nz)))))) := eq_refl', 'f1_status'),
    ('Rv64Imm', ['andM_mod', 'shr_step', 'fld', 'horner_step', 'top_bit', 'congr4', 'taildec_shift', 'sdec_shift', 'itype_dec_shift', 'stype_dec_shift', 'btype_dec_shift', 'bimm_rec', 'bimm_even', 'btype_imm', 'btype_int_imm', 'jtype_dec_shift', 'jimm_rec', 'jimm_even', 'jtype_imm', 'jtype_int_imm', 'reg_bimm', 'reg_jimm', 'shl_dist', 'flat_step', 'btype_val', 'bacc_flat', 'btype_word', 'btype_arith', 'jtype_val', 'jacc_flat', 'jtype_word', 'jtype_arith'], # Mutant at bimm_rec.
     '(mul (add (mul X (pow2 one)) Q) (pow2 six)) Y) (pow2 four)) P', '(mul (add (mul X (pow2 one)) Q) (pow2 five)) Y) (pow2 four)) P', 'bimm_rec'),
    ('KPrintDecN', ['kd_vadd', 'kd_vmul', 'kd_vsub', 'kdq_mt', 'kdq_m256', 'kdq_vs8', 'kd_vle32', 'kd_p2', 'kd_lt', 'kd_half2', 'kd_half_s', 'kd_half_all', 'kd_h', 'kd_32', 'kd_h256', 'kd_hl32', 'kd_l32', 'kd_pr', 'kd_pk', 'kd_g', 'kd_none', 'kd_some', 'kd_map', 'kd_po', 'kd_po2', 'kd_sn', 'kd_rel', 'kd_below', 'kd_slot', 'kd_t29', 'kd_t28', 'kd_t27', 'kd_t26', 'kd_t25', 'kd_t24', 'kd_t23', 'kd_t22', 'kd_t21', 'kd_t20', 'kd_t19', 'kd_t18', 'kd_t17', 'kd_t16', 'kd_t15', 'kd_t14', 'kd_t13', 'kd_t12', 'kd_t11', 'kd_t10', 'kd_t9', 'kd_t8', 'kd_t7', 'kd_t6', 'kd_t5', 'kd_t4', 'kd_t3', 'kd_t2', 'kd_t1', 'kd_t0', 'kd_parse'], # Mutant at kd_lt.
     'kdOne x one ea (eq_refl one)', 'kdOne x one ea (eq_refl zero)', 'kd_lt'),
    ('KPrintDecE', ['sp_has', 'kd_nat', 'kd_at', 'kd_hv_eq', 'kd_bt_eq', 'kd_par', 'kd_cong', 'kd_bx', 'kd_decode'], # Mutant at kd_nat.
     'ih (eq_refl one))', 'ih (eq_refl zero))', 'kd_nat'),
    ('KPrintAccN', ['ka_imp', 'ka_and', 'ka_bl', 'kn_eq', 'ka_rd', 'ka_at', 'ka_mod8', 'ka_c0', 'ka_c1', 'ka_c2', 'ka_c3', 'ka_c4', 'ka_c5', 'ka_c6', 'ka_c7', 'ka_c8', 'ka_c9', 'ka_c10', 'ka_c11', 'ka_c12', 'ka_c13', 'ka_c14', 'ka_c15', 'ka_c16', 'ka_c17', 'ka_c18', 'ka_argok'], # Mutant at ka_bl.
     '=> ih y))', '=> ih x))', 'ka_bl'),
    ('KPrintAccR', ['ka_hand', 'ka_and_eq', 'ka_atc', 'ka_match', 'ka_admit', 'ka_off', 'ka_some', 'ka_data', 'ka_nz', 'ka_litg', 'ka_lit', 'ka_len', 'ka_rest', 'ka_accepts'], # Mutant at ka_litg.
     '(eq_refl one)) (ih (nadd p kdOne) h4)', '(eq_refl zero)) (ih (nadd p kdOne) h4)', 'ka_litg'),
    ('KPrintScanN', ['ks_none', 'ks_nil', 'ks_pick', 'ks_pick2', 'ks_cons', 'ks_step', 'ks_body', 'ks_scan'], # Mutant at ks_step.
     '(kd_nat w);', '(eq_refl w);', 'ks_step'),
    ('Rv64Zero', ['rz_ne27', 'rz_ne27r', 'rz_keep', 'rz_andl', 'rz_andr', 'rz_isz', 'rz_lift_inv', 'rz_err', 'rz_nb_inv', 'rz_lb_inv', 'rz_step_inv', 'rz_fb', 'rz_rc', 'rz_wk1', 'rz_wk2', 'rz_wkeep', 'rz_relLi2x', 'rz_relLi', 'rz_init0', 'rz_init', 'rz_ld0', 'rz_st0', 'rz_gp', 'rz_simB', 'rz_drop0', 'rz_drop_len', 'rz_drop_get', 'rz_instr', 'rz_layout', 'rz_len', 'lowerProgram_zero_correct', 'lowerProgram_ordinary_correct', 'rz_ex_uses', 'rz_ex_uninit', 'rz_ex_branch', 'rz_ex_initB', 'rz_ex_init'], # Mutant at rz_ne27.
     'theorem rz_ne27 (rd : Nat) (h : Le rd r6n26) : Same (beq rd rzN27) no :=', 'theorem rz_ne27 (rd : Nat) (h : Le rd r6n26) : Same (beq rd rzN27) yes :=', 'rz_ne27'),
    ('Rv64BranchWord', ['bw_pred_lt', 'bw_sub_pred', 'bw_sub_add2', 'bw_mod_mul', 'bw_zsub_nat', 'bw_zmul4_pos', 'bw_zmul4_neg', 'bw_pow2_k4', 'bw_off_fwd', 'bw_off_bwd', 'bw_off_bits', 'bz_word', 'bw_pow2_le_succ', 'jmp_word'], # Mutant at bw_off_bits.
     'theorem bw_off_bits (k t pc : Nat) (hb : Le pc (add t (pow2 k))) :\n    Eq Nat (mul four (natMod (natSub (add t (pow2 k)) pc) (pow2 k))) (bits (zmul (ofNat four) (zsub (ofNat t) (ofNat pc))) (add k two))', 'theorem bw_off_bits (k t pc : Nat) (hb : Le pc (add t (pow2 k))) :\n    Eq Nat (mul four (natMod (natSub (add t (pow2 k)) pc) (pow2 k))) (bits (zmul (ofNat four) (zsub (ofNat t) (ofNat pc))) (add k three))', 'bw_off_bits'),
    ('KPrintCfgN', ['kg_all_map', 'kg_any_map', 'kg_all_imp', 'kg_elem', 'kg_calls', 'kg_find', 'kg_expected', 'kg_callee', 'kg_obeq', 'kg_edges', 'kg_row', 'kg_rowd', 'kg_rows', 'kg_cov', 'kg_bytes', 'kg_entry', 'kg_inst', 'kg_cfg', 'kg_graph'], # Mutant at kg_bytes.
     '(eq_refl one)) (ih (nadd o kdOne) c))', '(eq_refl zero)) (ih (nadd o kdOne) c))', 'kg_bytes'),
    ('Rv64Exec', ['rx_map_get', 'rx_lookup', 'rx_pick', 'rx_le_of_sub', 'rx_target', 'rx_using', 'rx_emit_eq', 'rx_program_eq', 'rx_enc_len', 'rx_words_inv', 'rx_core', 'rx_words_correct', 'rx_srun_of_fetched', 'rx_fetched_correct', 'rx_ex_l0', 'rx_ex_l1', 'rx_ex_g3', 'rx_ex_lookup', 'rx_ex_res', 'rx_ex_out', 'rx_ex_back', 'rx_ex_prog', 'rx_ex_bad'], # Mutant at rx_lookup.
     'ilistRec (fun (l : IList) => NList) (cons zero nil)', 'ilistRec (fun (l : IList) => NList) (cons one nil)', 'rx_lookup'),
    ('KPrintMarksN', ['kg_pick', 'kg_pickb', 'kg_leq', 'kg_oeq', 'kg_reg', 'kg_actn', 'kn_val_eq', 'kg_acteq', 'kg_eveq', 'kg_treq', 'kg_orgeq', 'kg_tageq', 'kg_sleq', 'kg_markseq', 'kg_nodeeq', 'kg_mset', 'kg_mread', 'kg_mark', 'kg_lookup', 'kg_getd', 'kg_fmap', 'kg_replace', 'kg_forget', 'kg_above', 'kg_step'], # Mutant at kg_above.
     '(eq_refl kc8)) el))))', '(eq_refl kc8)) es))))', 'kg_above'),
    ('KPrintWalkN', ['kg_l64', 'kg_mstep', 'kg_after', 'kg_mm', 'kg_mapp', 'kg_kidv', 'kg_kids', 'kg_some_map', 'kg_elemn', 'kg_wn', 'kg_wcons', 'kg_t1', 'kg_t3', 'kg_wc2', 'kg_walk', 'kg_seed', 'kg_dec', 'kg_explore'], # Mutant at kg_explore.
     '(kg_seed b f ef) (kg_walk', '(kg_seed b f (eq_refl (val f))) (kg_walk', 'kg_explore'),
    ('KPrintClosedN', ['kg_rng', 'kg_chain', 'kg_use', 'kg_mdi', 'kg_carries', 'kg_osome', 'kg_lk', 'kg_ag', 'kg_agi', 'kg_stepok', 'kg_noi', 'kg_node', 'kg_closed'], # Mutant at kg_closed.
     '(kg_seed b f ef)', '(kg_seed b f (eq_refl (val f)))', 'kg_closed'),
    ('LinNorm', ['ntz_val', 'nt_sound', 'tadd_sound', 'pick_tadd_sound', 'mulT_sound', 'tmul_sound', 'lq_add0', 'lq_mul_assoc', 'lq_cong2', 'lq_mcong2', 'lq_andl', 'lq_andr', 'lq_isz', 'lq_lvz', 'lq_lvadd', 'lq_lvscale', 'lq_lfscale', 'lq_unit', 'lq_toN', 'lq_pow', 'lq_const', 'lq_sound', 'lq_lveq', 'lq_decide', 'lq_ex', 'lq_ex_nonlin'], # Mutant at lq_ex.
     '(lqm (lqn five) (lqp seven))', '(lqm (lqn four) (lqp seven))', 'lq_ex'),
    ('KPrintCheckN', ['kg_bodies', 'kg_filt', 'kg_tblv', 'kg_table', 'kg_any_imp', 'kg_puts', 'kg_prints_o', 'kg_prints_d', 'kg_prints', 'kg_some1', 'kg_pc', 'kg_hit1', 'kg_rowc', 'kg_check'], # Mutant at kg_table.
     '(eq_refl (val (tS t))) l s1 g1', '(eq_refl (val (tF t))) l s1 g1', 'kg_table'),
    ('NativeLoop', ['wlen_app', 'nl_runs_intro', 'nl_tr_nil', 'nl_ap_tail', 'nl_ap_sep', 'nl_post', 'nl_input_tr', 'nl_apart_tr', 'nl_ex_elim', 'nl_step', 'nl_tr_cons', 'traverse', 'nl_e_safe', 'nl_e_enc', 'nl_ok1', 'nl_ok10', 'nl_ok12', 'nl_cg_post', 'nl_ap_drop', 'nl_cg_eval', 'nl_st_m', 'nl_st_1', 'nl_st_2', 'nl_st_10', 'nl_st_12', 'nl_cg_v', 'nl_trh_tr', 'codegen_run', 'codegen_run_gen', 'nl_len1', 'nl_len3', 'nl_len4', 'nl_cb_li', 'nl_cb_add', 'nl_cb_sub', 'nl_cb_ld', 'nl_cb_st', 'nl_cb_fe', 'nl_cb_nil', 'nl_cb', 'output_bound', 'nl_ex_cg', 'nl_ex_ob'], # Mutant at nl_cg_post.
     '(wlen_app (cons nl73 nil) W)', '(wlen_app (cons nl73 nil) (cons nl73 W))', 'nl_cg_post'),
    ('NativeReference', ['nrf_intro', 'nrf_app', 'nrf_kassoc', 'nrf_step', 'lowered', 'nrf_ne27', 'nrf_nz', 'nrf_nouse', 'reference', 'nrf_ex', 'nrf_ex_nil'], # Mutant at nrf_nouse.
     '(fun (h : AllSup (nilL Basic)) (P : Bit -> Prop) (p : P no) => p)', '(fun (h : AllSup (nilL Basic)) (P : Bit -> Prop) (p : P yes) => p)', 'nrf_nouse'),
    ('Rv64Translator', ['execute_published', 'rt_ex'], # Mutant at rt_ex.
     '(eq_refl (rxwok (cons (riEncode recall) nil))) (eq_refl (cons (riEncode recall) nil))', '(eq_refl (rxwok (cons (riEncode recall) nil))) (eq_refl (cons (riEncode recall) (cons zero nil)))', 'rt_ex'),
    ('PrimeArith', ['tw_succ', 'par_tw', 'half_tw', 'half_tw1', 'par_tw1', 'pb_par', 'pb_half', 'cons_bit', 'cons_rest', 'pnz_val', 'pcv', 'val_pcan', 'zero_pcan', 'pcan_eta', 'pcan_cons', 'inj_step', 'pcan_inj', 'below_none', 'below_tw', 'below_add', 'below_up', 'below_le', 'lowK_small', 'wrap1', 'lowK_wrap', 'val_pow2N', 'padd_val', 'psub_val', 'a_bound', 'b16', 'b8', 'store2', 'b32', 'a_bound6', 'store32', 'store8'], # Mutant at store8.
     ' N (pcan (psub (padd a (n0 (n0 (n0 (n1 nz)))) u64) ', ' N (pcan (psub (padd a (n1 (n0 (n0 (n1 nz)))) u64) ', 'store8'),
    ('PrimeClear', ['clr_pass', 'cpass_eq', 'zg_pass', 'clr_walk', 'andB_in', 'cw_cat'], # Mutant at zg_pass.
     'it (offB (pcan (padd a (n0 (n0 (n0 (n1 nz)))) u64))', 'it (offB (pcan (padd a (n1 (n0 (n0 (n1 nz)))) u64))', 'zg_pass'),
    ('PrimeClearEnd', ['o2_fin', 'cpass_fin', 'clr_all'], # Mutant at cpass_fin.
     'ff0 cx dx di z)) (prMk (n1 (n1 (n0 (n1 (n1 (n0 (n0 ', 'ff0 cx dx di z)) (prMk (n0 (n1 (n0 (n1 (n1 (n0 (n0 ', 'cpass_fin'),
    ('PrimeLink', ['lnk_pass', 'lnk_post', 'lchain', 'off32', 'lpost_eq', 'lg_pass', 'lnk_walk', 'lw_15', 'la_15', 'ld_15', 'la_14', 'lc_15', 'lnk_15', 'lnk_all'], # Mutant at lnk_15.
     'eq_subst N (lkA kL nz) (n1 (n1 (n1 (n1 nz)))) (fun ', 'eq_subst N (lkA kL nz) (n0 (n1 (n1 (n1 nz)))) (fun ', 'lnk_15'),
    ('PrimeRun', ['push_off', 'eag', 'pr_entry', 'entry_eq', 'pr_cursor', 'cursor_eq', 'pr_greet', 'greet_eq', 'pr_stop', 'pjoin', 'pjoin_eq', 'nD_val', 'nF_val', 'prime_runs'], # Mutant at pr_stop.
     'prun (succ zero) (prMk (n0 (n1 (n0 (n0 (n0 (n1 (n1 ', 'prun (succ zero) (prMk (n1 (n1 (n0 (n0 (n0 (n1 (n1 ', 'pr_stop'),
    ('PrimeRead', ['ne_self', 'miss', 'miss_up', 'skip', 'hit', 'shift', 'v_nx', 'v_p8', 'pm2_skip', 'zg_len', 'clr_below', 'ar', 'clr_above', 'lkm_skip', 'lnk_read', 'tw_below', 'lb3', 'lt_trans', 'lo21', 'v_4k', 'p_end', 'v_end', 'sent', 'miss_lo', 'p_lo', 'v_lo', 'sent_5ffff8', 'sent_601000', 'sent_11b010', 'sent_11b020'], # Mutant at p_lo.
     'orem p_lo : Eq N (padd (n0 (n0 (n0 (n1 (n1 (n1 (n1 ', 'orem p_lo : Eq N (padd (n1 (n0 (n0 (n1 (n1 (n1 (n1 ', 'p_lo'),
    ('PrimeGPa', ['neq_off', 'keepv', 'pm2_keep', 'pm2_h0', 'pm2_h8', 'ch_0', 'cj_0', 'cj_1', 'cj_ss', 'clr_hit', 'v_oI', 'v_gpo', 'v_gp', 'v_at', 'e_ff0', 'r_ff0', 'v_ff0', 'gp_lo', 'gp_510', 'gp_511', 'gp_clear', 'lkm_bit', 'v_lnD', 'lnk_off'], # Mutant at lkm_bit.
     't N (neq b (pcan (psub (padd d (n0 (n0 (n0 (n0 (n0 (n1 nz)))))) u64', 't N (neq b (pcan (psub (padd d (n1 (n0 (n0 (n0 (n0 (n1 nz)))))) u64', 'lkm_bit'),
    ('PrimeGPb', ['lk_flat', 'e_d0', 'e_d15', 'e_kc'], # Mutant at e_kc.
     ' N (pcan (nadd q600000 (n0 (n0 (n0 (n0 (n0 (n1 (n1 ', ' N (pcan (nadd q600000 (n1 (n0 (n0 (n0 (n0 (n1 (n1 ', 'e_kc'),
    ('PrimeGPd', ['vg_eq'], # Mutant at vg_eq.
     'q_congr N N (lkF kL nz (n0 (n0 (n0 (n1 (n1 (n0 (n0 ', 'q_congr N N (lkF kL nz (n1 (n0 (n0 (n1 (n1 (n0 (n0 ', 'vg_eq'),
    ('PrimeMut', ['pstep_bad', 'mag1003d5', 'pm1003d5_1003d5', 'prime_mut_1003d5'], # Mutant at pm1003d5_1003d5.
     ') : Eq PrDec (pfetch m (n1 (n0 (n1 (n0 (n1 (n0 (n1 ', ') : Eq PrDec (pfetch m (n0 (n0 (n1 (n0 (n1 (n0 (n1 ', 'pm1003d5_1003d5'),
    ('PrimeMutB', ['mag11e199', 'pm11e199_11e180', 'pm11e199_11e187', 'pm11e199_11e18b', 'pm11e199_11e193', 'pm11e199_11e199', 'prime_mut_11e199'], # Mutant at prime_mut_11e199.
     ' : Eq PrOS (prun (succ (succ (succ (succ (succ zero))))) (prMk (n0 (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 ', ' : Eq PrOS (prun (succ (succ (succ (succ (succ zero))))) (prMk (n1 (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 ', 'prime_mut_11e199'),
    ('PrimeMutC', ['mag11e1d4', 'pm11e1d4_11e1c0', 'pm11e1d4_11e1c3', 'pm11e1d4_11e1c7', 'pm11e1d4_11e1c9', 'pm11e1d4_11e1cc', 'pm11e1d4_11e1d4', 'prime_mut_11e1d4'], # Mutant at prime_mut_11e1d4.
     ' (z : Bit) (hA : Agree m) : Eq PrOS (prun (succ (succ (succ (succ (succ (succ zero)))))) (prMk (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 (n0 (n0 (n0 (n1 nz))))))))))))))', ' (z : Bit) (hA : Agree m) : Eq PrOS (prun (succ (succ (succ (succ (succ (succ zero)))))) (prMk (n1 (n0 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n0 (n0 (n0 (n0 (n1 (n1 (n1 (n1 (n0 (n0 (n0 (n1 nz))))))))))))))', 'prime_mut_11e1d4'),
    ('PrimeFetchA', ['pf_1003d5', 'pf_11e160', 'pf_11e165', 'pf_11e16a', 'pf_11e175'], # Mutant at pf_11e175.
     ') : Eq PrDec (pfetch m (n1 (n0 (n1 (n0 (n1 (n1 (n1 ', ') : Eq PrDec (pfetch m (n0 (n0 (n1 (n0 (n1 (n1 (n1 ', 'pf_11e175'),
    ('PrimeFetchB', ['pf_11e180', 'pf_11e187', 'pf_11e18b', 'pf_11e193', 'pf_11e199'], # Mutant at pf_11e199.
     ') : Eq PrDec (pfetch m (n1 (n0 (n0 (n1 (n1 (n0 (n0 ', ') : Eq PrDec (pfetch m (n0 (n0 (n0 (n1 (n1 (n0 (n0 ', 'pf_11e199'),
    ('PrimeFetchC', ['pf_11e19b', 'pf_11e1a7', 'pf_11e1ac', 'pf_11e1ae', 'pf_11e1b5'], # Mutant at pf_11e1b5.
     ') : Eq PrDec (pfetch m (n1 (n0 (n1 (n0 (n1 (n1 (n0 ', ') : Eq PrDec (pfetch m (n0 (n0 (n1 (n0 (n1 (n1 (n0 ', 'pf_11e1b5'),
    ('PrimeFetchD', ['pf_11e1c0', 'pf_11e1c3', 'pf_11e1c7', 'pf_11e1c9', 'pf_11e1cc'], # Mutant at pf_11e1cc.
     ') : Eq PrDec (pfetch m (n0 (n0 (n1 (n1 (n0 (n0 (n1 ', ') : Eq PrDec (pfetch m (n1 (n0 (n1 (n1 (n0 (n0 (n1 ', 'pf_11e1cc'),
    ('PrimeFetchE', ['pf_11e1d4', 'pf_11e1d8', 'pf_11e1db', 'pf_11e1dd'], # Mutant at pf_11e1dd.
     ') : Eq PrDec (pfetch m (n1 (n0 (n1 (n1 (n1 (n0 (n1 ', ') : Eq PrDec (pfetch m (n0 (n0 (n1 (n1 (n1 (n0 (n1 ', 'pf_11e1dd'),
    ('PrimeModel', ['prun_add'], # Mutant at prun_add.
     '(k : Nat) : forall (n : Nat), PRunAdd k n', '(k : Nat) : forall (n : Nat), PRunAdd (succ k) n', 'prun_add'),
    ('PrimeStep', ['pstep_ok', 'pstep_at', 'prun_step', 'andB_l', 'andB_r', 'notB_yes'], # Mutant at notB_yes.
     '(h : Eq Bit (notB a) yes) : Eq Bit a no', '(h : Eq Bit (notB a) yes) : Eq Bit a yes', 'notB_yes'),
    ('PrimeClearW', ['cw_0', 'ak_0', 'cw_1', 'ak_1', 'cw_2', 'ak_2', 'cw_3', 'ak_3', 'cw_4', 'ak_4', 'cw_5', 'ak_5', 'cw_6', 'ak_6', 'cw_7', 'ak_7', 'cwt_6', 'cwt_5', 'cwt_4', 'cwt_3', 'cwt_2', 'cwt_1', 'cwt_0', 'cw_all', 'ak_cat', 'akt_6', 'akt_5', 'akt_4', 'akt_3', 'akt_2', 'akt_1', 'akt_0', 'ak_all'], # Mutant at ak_all.
     'theorem ak_all : Eq N (aK k255 q600000) q600ff0', 'theorem ak_all : Eq N (aK k255 q600000) q600000', 'ak_all'),
    ('PrimeGPe', ['gp_table', 'no_holds', 'cb', 'r8_t8', 'v_gp8', 'gp_lt', 'gp_cleared'], # Mutant at gp_cleared.
     'gp_clear m w (val x) hb)', 'gp_clear m w (val x) hx)', 'gp_cleared'),
    ('PrimeGPc', ['read_top'], # Mutant at read_top.
     '(add XQ (val o))) : Eq N (pread', '(add XQ (val o))) : Eq Nat (pread', 'read_top'),
    ('PrimeGP', ['gp_final', 'sp_word'], # Mutant at sp_word.
     'theorem sp_word (m : PrMem) : Eq N (pread', 'theorem sp_word (m : PrMem) : Eq Nat (pread', 'sp_word'),
    ('NativeBasicSafe', ['nb_sel', 'nb_brun_fm', 'run_ok', 'nb_end_lt', 'nb_sq', 'nb_ldk', 'nb_addk', 'nb_ldS', 'nb_addS', 'nb_read_ok', 'read_safe', 'nb_srun_fm', 'nb_r8', 'nb_addOK', 'nb_lt_add', 'double_ok', 'double_safe', 'nb_le_mulp', 'nb_f2', 'nb_e2', 'nb_f3', 'nb_f7', 'nb_f8', 'field_ok', 'nb_fld_lt', 'nb_fo_tail', 'fields_ok', 'nb_word_ok', 'nb_wd2', 'nb_tail_ok', 'emitChunk_ok', 'emitChunk_straight', 'emitChunk_safe', 'nb_co_room', 'nb_co_base', 'nb_co_tail', 'nb_co_head', 'emitChunks_ok', 'nb_ex_read', 'nb_ex_field', 'nb_p2le', 'nb_mul_l', 'nb_term', 'nb_pow_nat', 'nb_p4_w', 'nb_val', 'nb_mul_succ', 'nb_m4', 'nb_w1', 'nb_word', 'nb_hex_step', 'nb_hex', 'nb_base', 'nb_2052', 'nb_fit', 'nb_cw', 'nb_bd_li', 'nb_bd_add', 'nb_bd_sub', 'nb_bd_ld', 'nb_bd_st', 'nb_bd_fe', 'ok_z', 'ok_nz', 'ok_both', 'ok_rej', 'ok_bounded', 'ok_canon', 'ok_dec', 'nb_keep_in', 'nb_rb_tr', 'nb_leaf', 'nb_lf', 'ok_three', 'ok_two', 'ok_li', 'ok_fence', 'ok_path0', 'ok_path1', 'ok_path2', 'ok_path3', 'ok_path4', 'ok_path5', 'nb_26', 'nb_rb_i', 'nb_r26', 'nb_r0', 'ds_li', 'ds_iadd', 'ds_isub', 'ds_ld', 'ds_st', 'ds_fence', 'ds_ldw', 'ds_stw', 'dispatch_ok', 'dispatch_safe', 'nb_ex_dispatch'], # Mutant at ds_fence.
     '(ok_fence s (nrE5 s) (nb_lf s ncFenceChunks nr_tpl_fence nb_bd_fe', '(ok_fence s (nrE4 s) (nb_lf s ncFenceChunks nr_tpl_fence nb_bd_fe', 'ds_fence'),
    ('NativeLiteralRuntime', ['nlr_yn', 'nlr_and_l', 'nlr_and_r', 'nlr_get', 'nlr_fetch', 'nlr_ne', 'nlr_upd', 'nlr_keep', 'nlr_frame', 'nlr_app', 'nlr_one', 'nlr_compile', 'nlr_br', 'nlr_c_divide', 'nlr_c_digit', 'nlr_c_large', 'nlr_c_push', 'nlr_c_basecase', 'nlr_c_emit', 'nlr_gen', 'nlr_ai', 'nlr_w_divide', 'nlr_w_digit', 'nlr_w_large', 'nlr_w_push', 'nlr_w_basecase', 'nlr_w_emit', 'nlr_src', 'nlr_writes', 'nlr_emit_frame', 'nlr_ex_keep4', 'nlr_ex_clob2'], # Mutant at nlr_w_emit.
     '(pick Bit (beq r three) yes', '(pick Bit (beq r four) yes', 'nlr_w_emit'),
    ('NativeLiteralProof', ['nlp_p63', 'nlp_yn', 'nlp_case', 'nlp_dbl_lt', 'nlp_sub_lt', 'nlp_ring_lo', 'nlp_ring_hi', 'nlp_y2', 'nlp_step_inv', 'nlp_scan_inv', 'nlp_lt_mul', 'nlp_div_gen', 'nlp_63', 'nlp_p63_split', 'nlp_scan_div', 'nlp_round_gen', 'nlp_4096', 'nlp_rounded_eq', 'nlp_ex_round'], # Mutant at nlp_round_gen.
     '(add H H)))) H) q (succ q)', '(add H H)))) H) q q', 'nlp_round_gen'),
    ('BusImage', ['bi_code', 'bi_pte', 'bi_bg'], # Mutant at bi_code.
     '(n0 (n1 nz)))))))))))))))))))))) (n0 (n0 (n0 (n1 (n0 (n0 (n1 nz)))))))) yes := eq', '(n0 (n1 nz)))))))))))))))))))))) (n1 (n0 (n0 (n1 (n0 (n0 (n1 nz)))))))) yes := eq', 'bi_code'),
    ('BusGo', ['bg_fire', 'bg_cpu', 'bg_io', 'ba_mov', 'ba_jmp', 'ba_cli', 'ba_cld', 'ba_zero', 'ba_store', 'bpick', 'ba_stos', 'be_page', 'be_dma', 'ba_re'], # Mutant at ba_cli.
     'Eq ScOS (sact rd ocli len (scMk pc r zf df ie st pr p2none)) (ossome (scMk (nadd pc (ofU len)) r zf df no st pr p2none))', 'Eq ScOS (sact rd ocli len (scMk pc r zf df ie st pr p2none)) (ossome (scMk (nadd pc (ofU len)) r zf df yes st pr p2none))', 'ba_cli'),
    ('BusVR', ['vr_bg', 'vr_xle', 'vr_sub', 'vr_win', 'vr_neq', 'vr_upd', 'vr_m0', 'vr_m1', 'vr_m2', 'vr_m3', 'vr_m4', 'vr_m5', 'vr_m6', 'vr_m7', 'vr_m8', 'vr_m9', 'vr_img', 'bv_add', 'bv_word'], # Mutant at bv_add.
     '(fun (z : Nat) => add z (val (ofU k))) e)', '(fun (z : Nat) => add (val (ofU k)) z) e)', 'bv_add'),
    ('BusWk', ['wk_mem_bump', 'wk_unf', 'wk_down', 'wk_miss', 'wk_leaf', 'vr_acc'], # Mutant at wk_miss.
     'Eq X86Mem (wrMem (walkBytes va (succ l) b w u x m)) m :=', 'Eq X86Mem (wrMem (walkBytes va (succ l) b w u x m)) (baccess m b) :=', 'wk_miss'),
    ('NativeLiteralExpand', ['nle_hh', 'nle_p_r6', 'nle_fits_pos', 'nle_fits_neg', 'nle_le_pred', 'nle_rest', 'nle_core_pp', 'nle_core_pn', 'nle_core_np', 'nle_core_nn', 'nle_core', 'nle_lin_hi', 'nle_hi32_e', 'nle_hiS_e', 'nle_hi32', 'nle_hiS', 'nle_lin_lo', 'nle_lo32_cong', 'nle_lo32_mod', 'nle_loS_mod', 'nle_lin_w', 'nle_lo32_zv', 'nle_zq_nat', 'nle_beq_nz', 'nle_zeq', 'nle_hk', 'nle_lo32_zeq', 'nle_loS_zeq', 'nle_itype', 'nle_enc_i', 'nle_enc_a', 'nle_b12', 'nle_enc_s', 'nle_enc_u', 'nle_and_yes', 'nle_fitsQ', 'nle_fits', 'nle_bits_view', 'nle_mod_view', 'nle_inb', 'nle_inb_inv', 'nle_enc_app', 'nle_opt', 'nle_div_lt', 'nle_q_pos', 'nle_le_mulK', 'nle_q_le', 'nle_sub_pred', 'nle_top_s', 'nle_top_gen', 'nle_r6p_pow2', 'nle_H_lt', 'nle_t1', 'nle_t2', 'nle_q_top', 'nle_cons2', 'nle_next_le', 'nle_next_eq', 'nle_lo_eq', 'nle_case2', 'nle_app2', 'nle_hiS_next', 'nle_case3', 'nle_expand_aux', 'nle_arg_lt', 'nle_sub_neg', 'nle_expand_eq', 'nle_r0_spec', 'nle_ex_eq', 'nle_ex_small'], # Mutant at nle_hh.
     'theorem nle_hh : Eq Nat (add nleH nleH) nleP := eq_refl nleP', 'theorem nle_hh : Eq Nat (add nleH nleH) nleH := eq_refl nleH', 'nle_hh'),
    ('NativeReject', ['nrj_rej', 'nrj_lebno', 'nrj_and_r', 'nrj_zyes', 'nrj_zno', 'nrj_b8', 'nrj_bnd', 'nrj_bndL', 'nrj_can', 'nrj_canL', 'nrj_three', 'nrj_two', 'nrj_fence', 'nrj_d0', 'nrj_d1', 'nrj_d2', 'nrj_d3', 'nrj_d4', 'nrj_d5', 'nrj_d6', 'nrj_disp', 'reject_dispatch', 'nrj_dec', 'nrj_bb1', 'nrj_bb2', 'bad_body', 'nrj_nz', 'nrj_lt_pred', 'nrj_q4', 'nrj_q5', 'nrj_loop_nil', 'nrj_acc4', 'nrj_inv_fr', 'nrj_sepX', 'nrj_tail', 'nrj_step', 'nrj_loop_cons', 'reject_loop', 'nrj_ex_disp', 'nrj_ex_loop'], # Mutant at nrj_rej.
     '(Eq Nat (sregs v nTwelve) one))))', '(Eq Nat (sregs v nTwelve) zero))))', 'nrj_rej'),
    ('NativeLiteralDivide', ['nld_inv_mk', 'nld_pick', 'nld_lb', 'nld_sc_succ', 'nld_pk', 'nld_snd', 'nld_fst', 'nld_qn', 'nld_rn', 'nld_yq', 'nld_yr', 'nld_nq', 'nld_nr', 'nld_out', 'nld_ync13', 'nld_ync14', 'nld_ync15', 'nld_ync16', 'nld_yfmNine', 'nld_ylv', 'nld_yes', 'nld_nnc13', 'nld_nnc14', 'nld_nnc15', 'nld_nnc16', 'nld_nfmNine', 'nld_nlv', 'nld_no', 'nld_r8', 'nld_scan_eq', 'nld_step', 'nld_i_mk', 'nld_exit', 'nld_nz', 'nld_scan_lf', 'nld_body', 'nld_hs', 'nld_scan_run', 'nld_dbl8', 'nld_dblf', 'nld_dblm', 'nld_ftr', 'nld_live_dbl', 'nld_flip', 'nld_rest_eq', 'nld_rest_res', 'nld_lv5', 'nld_fin_run', 'nld_m8', 'nld_er', 'nld_mod', 'nld_finish_run', 'nld_live_refl', 'nld_pre', 'nld_live_s0', 'nld_s0_16', 'nld_sc0q', 'nld_sc0r', 'nld_init_g', 'nld_init', 'nld_divide_run', 'nld_ex_run', 'nld_ex_zero', 'nld_code'], # Mutant at nld_ync15.
     'def nldPost : Stmt := sseq (sbasic (iadd nc14 nc14 nc14)) (sbasic (isub nc15 nc15 fmNine))', 'def nldPost : Stmt := sseq (sbasic (iadd nc14 nc14 nc14)) (sbasic (iadd nc15 nc15 fmNine))', 'nld_ync15'),
    ('NativeLiteralStack', ['nls_mk', 'nls_rest_eq', 'nls_rest_z', 'nls_save_z', 'nls_save_p', 'nls_save_n', 'nls_lg_nc18', 'nls_lg_nc19', 'nls_lg_nc20', 'nls_lg_five', 'nls_lg_nc17', 'nls_pi18', 'nls_p18', 'nls_pi19', 'nls_p19', 'nls_pi20', 'nls_p20', 'nls_pi5', 'nls_p5', 'nls_p17', 'nls_ni18', 'nls_n18', 'nls_ni19', 'nls_n19', 'nls_ni20', 'nls_n20', 'nls_ni5', 'nls_n5', 'nls_n17', 'nls_lg_m', 'nls_lg_two', 'nls_lg_three', 'nls_lg_four', 'nls_pim', 'nls_pm', 'nls_pitwo', 'nls_ptwo', 'nls_pithree', 'nls_pthree', 'nls_pifour', 'nls_pfour', 'nls_nim', 'nls_nm', 'nls_nitwo', 'nls_ntwo', 'nls_nithree', 'nls_nthree', 'nls_nifour', 'nls_nfour', 'nls_4095', 'nls_res_elim', 'nls_ready_elim', 'nls_za', 'nls_save_pos', 'nls_save_neg', 'nls_save_case', 'nls_save_run', 'nls_push_run', 'nls_sub0', 'nls_ex_ready', 'nls_ex_push', 'nls_code'], # Mutant at nls_pi5.
     '(iadd five five nc13)', '(iadd five five nc18)', 'nls_pi5'),
    ('NativeLiteralOutput', ['nlo_mkstack', 'nlo_s0', 'nlo_s18', 'nlo_s19', 'nlo_s20', 'nlo_sl', 'nlo_stack_frame', 'nlo_wnil', 'nlo_wrote_eq', 'nlo_mono', 'nlo_skip', 'nlo_ifz', 'nlo_md', 'nlo_e4', 'nlo_v2', 'nlo_v3', 'nlo_vlow', 'nlo_vup', 'nlo_vshort', 'nlo_vpop', 'nlo_al_nz', 'nlo_cons1', 'nlo_straight', 'nlo_chunk_run', 'nlo_safe_low', 'nlo_safe_up', 'nlo_safe_short', 'nlo_safe_pop', 'nlo_cp_elim', 'nlo_lp_elim', 'nlo_low_run', 'nlo_upper_run', 'nlo_short_run', 'nlo_tl2', 'nlo_roll_run', 'nlo_w_roll', 'nlo_pop_run', 'nlo_wstep', 'nlo_mono_w', 'nlo_sfx_w', 'nlo_nz18', 'nlo_drain_run', 'nlo_ex_stack', 'nlo_ex_drain', 'nlo_ex_suffix', 'nlo_ex_al', 'nlo_code_emit', 'nlo_code_base'], # Mutant at nlo_roll_run.
     '(sbasic (iadd nc18 nc18 nc19))', '(sbasic (iadd nc18 nc18 nc20))', 'nlo_roll_run'),
    ('BusSa1', ['b0w7me0', 'b0w7_walk', 'b0w7_me', 'b0_me8', 'b0_vr8', 'b0_cs8', 'b0_hd8', 'b0_pc8', 'b0_ea8', 'b0_me9', 'b0_vr9', 'b0_hf8', 'b0_dw9', 'b0_he9', 'b0_me10', 'b0_vr10', 'b0_y9', 'b0_cs10', 'b0_hd10', 'b0_pc10', 'b0_ea10', 'b0_me11', 'b0_vr11', 'b0_hf10', 'b0_cs11', 'b0_hd11', 'b0_pc11', 'b0_me12', 'b0_vr12', 'b0_hf11', 'b0_cs12', 'b0_hd12', 'b0_pc12', 'b0_me13', 'b0_vr13', 'b0_hf12', 'b0_cs13', 'b0_hd13', 'b0_g013', 'b0_g113', 'b0_g213', 'b0_su13', 'b0_ea13', 'b0_me14', 'b0_vr14', 'b0_hf13', 'b0_he14', 'b0w14k30', 'b0w14k31', 'b0w14k32', 'b0w14k33', 'b0w14k34', 'b0w14k35', 'b0w14k36', 'b0w14k37', 'b0w14r3', 'b0w14s3', 'b0w14h3', 'b0w14p3', 'b0w14y3', 'b0w14v3', 'b0w14me3', 'b0w14b3', 'b0w14k20', 'b0w14k21', 'b0w14k22', 'b0w14k23', 'b0w14k24', 'b0w14k25', 'b0w14k26', 'b0w14k27', 'b0w14r2', 'b0w14s2'], # Mutant at b0_hd13.
     'def b0O13 : ScOp := ostos', 'def b0O13 : ScOp := ohlt', 'b0_hd13'),
    ('NativeLiteralBase', ['nlb_code', 'nlb_e1', 'nlb_e2', 'nlb_e3', 'nlb_z', 'nlb_nz', 'nlb_lt4096', 'nlb_63', 'nlb_m', 'nlb_4095', 'nlb_ly', 'nlb_lv', 'nlb_sw_yes', 'nlb_sw_no', 'nlb_al_yes', 'nlb_al_no', 'nlb_twg', 'nlb_tw_no', 'nlb_tbg', 'nlb_dig', 'nlb_topg', 'nlb_at', 'nlb_w0', 'nlb_fix', 'nlb_c2', 'nlb_tbk', 'nlb_tbw', 'nlb_sh_y', 'nlb_sh_n', 'nlb_short', 'nlb_ut_yg', 'nlb_ut_y', 'nlb_ut_n', 'nlb_ut', 'nlb_upper', 'nlb_rk', 'nlb_rs', 'nlb_ri', 'nlb_uk', 'nlb_uw', 'nlb_u5', 'nlb_u3', 'nlb_u8', 'nlb_ux', 'nlb_us', 'nlb_u8x', 'nlb_base_run', 'nlb_ex_base', 'nlb_ex_e1'], # Mutant at nlb_ex_e1.
     'nlb_e1 five yes zero zero (eq_refl yes)', 'nlb_e1 five yes zero nc2048 (eq_refl yes)', 'nlb_ex_e1'),
    ('NativeBranchBounds', ['nbb_subz', 'nbb_zsub', 'nbb_le4', 'nbb_lt4', 'nbb_le4_inv', 'nbb_lt4_inv', 'nbb_pred_lt', 'nbb_lt_pred', 'nbb_l1', 'nbb_l1r', 'nbb_l2', 'nbb_n2', 'nbb_n2r', 'nbb_tg_pos', 'nbb_tg_neg', 'target_guard', 'nbb_g_pos', 'nbb_g_neg', 'nbb_guard', 'nbb_p4', 'branch_guard', 'jump_guard', 'nbb_h2', 'nbb_r_pos', 'nbb_r_neg', 'residue_eq', 'nbb_hb', 'nbb_two', 'branch_fields', 'jump_fields', 'nbb_ex_res', 'nbb_ex_hb'], # Mutant at nbb_hb.
     'le_trans pc t (add t H) y (le_add_r t H)', 'le_trans pc t (add t H) y (le_add_r t t)', 'nbb_hb'),
    ('NativeLiteralEmit', ['nlem_os', 'nlem_b31', 'nlem_f0', 'nlem_f1', 'nlem_f2', 'nlem_f3', 'nlem_f4', 'nlem_f5', 'nlem_f6', 'nlem_f7', 'nlem_f8', 'nlem_f9', 'nlem_fs', 'nlem_spell', 'nlem_m63', 'nlem_w', 'nlem_neg', 'nlem_mag', 'nlem_h', 'nlem_k', 'nlem_rs', 'nlem_list', 'nlem_emit_run', 'nlem_ex_mag'], # Mutant at nlem_f9.
     'theorem nlem_f9 : Eq Nat nl0x13 o19', 'theorem nlem_f9 : Eq Nat nl0x13 o27', 'nlem_f9'),
    ('NativeLiteralRun', ['nlrn_mul_le', 'nlrn_div_lt', 'nlrn_sub_lt', 'nlrn_pred_le', 'nlrn_pick_lt', 'nlrn_2048', 'nlrn_2048_lt', 'nlrn_mul_ge', 'nlrn_pp', 'nlrn_d63', 'nlrn_next_bd', 'nlrn_next_eq', 'nlrn_lpred', 'nlrn_sm', 'nlrn_big', 'nlrn_leno', 'nlrn_2048_31', 'nlrn_r17', 'nlrn_wz', 'nlrn_rest', 'nlrn_small', 'nlrn_list', 'nlrn_step', 'nlrn_br', 'nlrn_body_run', 'nlrn_if', 'nlrn_mb', 'nlrn_m', 'nlrn_stk', 'nlrn_sg', 'nlrn_17', 'nlrn_5', 'nlrn_rdg', 'nlrn_sl', 'nlrn_st', 'nlrn_g2', 'nlrn_bs', 'nlrn_b3', 'nlrn_pw', 'nlrn_p3', 'nlrn_63', 'nlrn_hy', 'nlrn_mono', 'nlrn_lfs', 'nlrn_emit_s', 'nlrn_st0', 'nlrn_room', 'nlrn_w0', 'nlrn_hk', 'nlrn_fin', 'nlrn_core0', 'nlrn_fin2', 'nlrn_mm', 'nlrn_m2', 'nlrn_core', 'nlrn_pp2', 'nlrn_key', 'nlrn_pd', 'nlrn_hi', 'nlrn_mag_lt', 'nlrn_chain', 'nlrn_sg2', 'nlrn_m5x', 'nlrn_p63_pos', 'nlrn_fromM', 'nlrn_start_g', 'nlrn_a63', 'nlrn_b64', 'nlrn_start_run'], # Mutant at nlrn_mul_ge.
     'le_add_l (mul P nc2047) P', 'le_add_l (mul P nc2048) P', 'nlrn_mul_ge'),
    ('NativePatchRoute', ['npr_split', 'npr_div1', 'npr_mul4_div', 'npr_p4', 'npr_scale', 'npr_4x2', 'npr_small', 'npr_lt_succ', 'npr_chk', 'npr_ring', 'npr_seg_step', 'npr_seg0', 'segment', 'npr_ex_routed', 'npr_bperm', 'npr_jperm', 'npr_p2', 'npr_dbl', 'npr_route4', 'b_route', 'j_route'], # Mutant at npr_ex_routed.
     'theorem npr_ex_routed : Eq Nat (npRouted no five two) (pow2 fmNine)', 'theorem npr_ex_routed : Eq Nat (npRouted no five two) (pow2 eight)', 'npr_ex_routed'),
    ('NativeLiteralFits', ['nle_and_yes', 'nle_fitsQ', 'nle_fits', 'nle_r6p_pow2'],
     # Mutant at nle_and_yes.
     '(eq_refl yes) (eq_refl no)', '(eq_refl yes) (eq_refl yes)', 'nle_and_yes'),
    ('NativePatchExec', ['npx_fr_refl', 'npx_fr_trans', 'npx_bne', 'npx_fr_u', 'npx_a7', 'npx_a8', 'npx_a9', 'npx_a16', 'npx_fr_s2', 'npx_c0', 'npx_c1', 'npx_step_b', 'step_run', 'scatter_run', 'npx_ut', 'npx_u_t'],
     # Mutant at npx_fr_refl.
     'theorem npx_fr_refl (s : MSt) : NpFr s s :=', 'theorem npx_fr_refl (s t : MSt) : NpFr s t :=', 'npx_fr_refl'),
    ('NativePatchRun', ['npg_block', 'npg_bind', 'npg_branch', 'npg_sc', 'npf_sc', 'npf_then', 'npg_then', 'npg_pure', 'npf_pure', 'npf_b', 'npg_b', 'npg_seq2', 'npg_body', 'npg_unroll', 'npg_start', 'npg_negN', 'npg_neg', 'npg_accept', 'npg_chk', 'npg_patch', 'patch_gen'],
     # Mutant at npg_pure.
     'theorem npg_pure : NpGE nbPure sskip := fun (n : Nat) => eq_refl (pair Unit SyGen unit (syMk n sskip))', 'theorem npg_pure : NpGE nbPure sskip := fun (n : Nat) => eq_refl (pair Unit SyGen unit (syMk (succ n) sskip))', 'npg_pure'),
    ('NativePatchProof', ['npq_start_eq', 'npq_st_yes', 'npq_c99', 'npq_c15', 'npq_n7', 'npq_nm', 'npq_nf', 'npq_ns', 'npq_st_no', 'npq_st', 'npq_chk_h', 'npq_neg_h', 'npq_iff', 'npq_tl', 'npq_pz', 'npq_pn', 'npq_pz2', 'npq_pn2', 'npq_prepZ', 'npq_prepH', 'prepared', 'npq_e18', 'npq_e10', 'npq_rg_y', 'npq_rg_n', 'range_iff', 'npq_rem_k', 'npq_rem', 'npq_rt_y', 'npq_rt_n', 'routed_eq', 'npq_ne7', 'npq_ne8', 'npq_ne9', 'npq_ne16', 'npq_f14', 'npq_upd3', 'npq_s16', 'npq_sR', 'npq_s7', 'npq_sm', 'npq_sf', 'npq_c7', 'npq_cm', 'npq_cf', 'npq_t4', 'npq_tm', 'npq_tf', 'npq_fin7', 'npq_finm', 'npq_finf', 'npq_st_fin', 'npq_fin', 'npq_acc', 'patch_run', 'npq_selm', 'npq_um', 'npq_rej', 'patch_reject', 'npq_out', 'npq_exec_p', 'patch_exec'],
     # Mutant at npq_ne7.
     'theorem npq_ne7 : Not (Eq Nat nb14 seven)', 'theorem npq_ne7 : Not (Eq Nat seven seven)', 'npq_ne7'),
    ('NativePatchDef', ['npq_br_u', 'npq_br_st', 'patch_branching'],
     # Mutant at npq_br_st.
     '(eq_refl yes) (eq_refl yes) j', '(eq_refl yes) (eq_refl no) j', 'npq_br_st'),
    ('NativePatchSafe', ['nps_pick_le', 'nps_pick_eq', 'nps_b_ok', 'nps_body_ok', 'nps_body_r7', 'nps_body_r14', 'nps_k', 'nps_q_step', 'nps_scatter', 'nps_pos_y', 'nps_pos_n', 'nps_pos_all', 'nps_pow_le', 'nps_pos', 'nps_a99', 'nps_a31', 'nps_a7', 'nps_a21', 'nps_m20', 'nps_b26', 'nps_bv', 'nps_e64', 'nps_31w', 'nps_neg_ok', 'nps_ng_r', 'nps_neg_r', 'nps_6f0', 'nps_7_31', 'nps_6f', 'nps_y7', 'nps_st_yes', 'nps_fl_sr', 'nps_qn_run', 'nps_fh', 'nps_hb', 'nps_no_ok', 'nps_fr7', 'nps_no_r7', 'nps_no_r14', 'nps_st_no', 'nps_start', 'start_safe', 'nps_lt_w', 'nps_w32y', 'nps_w32n', 'nps_w32', 'nps_36', 'nps_room', 'nps_acc_g', 'accept_safe', 'nps_ck_ok', 'nps_2u', 'nps_ck_r', 'nps_hr_tr', 'nps_addr_tr', 'nps_ok_g', 'patch_ok', 'patch_safe', 'scatter_safe', 'nps_rp_gen', 'nps_lo', 'nps_rpg', 'readPair_ok'],
     # Mutant at nps_rpg.
     '(nps_lo E (sregs s nEleven) (sregs s nc15) base dst)', '(nps_lo E (sregs s nEleven) (sregs s nThirteen) base src)', 'nps_rpg'),
    ('NativePassSel', ['npp_wl_enc', 'emitted_le', 'npp_ne', 'npp_and_l', 'npp_and_r', 'npp_kb', 'npp_sel_p', 'keep26', 'checked26', 'npp_rb', 'npp_rz', 'npp_rnz', 'npp_rs', 'npp_done', 'npp_rbr', 'npp_rsv_brun', 'reserve_run', 'npp_bd', 'npp_dtr', 'npp_d_r2', 'basic_run', 'npp_lw1', 'npp_lw2', 'npp_lb', 'npp_lw', 'npp_ll1', 'npp_ll2', 'npp_ll3', 'npp_ll', 'npp_lfin', 'npp_lspec', 'npp_l2tr', 'npp_lpost', 'npp_runs_mono', 'literal_run', 'npp_r3', 'npp_t3', 'npp_lo', 'npp_bsel', 'select_run', 'npp_dm', 'npp_dr', 'npp_w26', 'npp_bvm', 'npp_bv2', 'npp_bum', 'npp_bmem', 'npp_bu1', 'npp_bu2', 'npp_bu26', 'npp_bu12', 'npp_bu10', 'npp_bv1', 'npp_bv10', 'npp_bv12', 'npp_bv26', 'npp_bpost', 'npp_tail', 'npp_from_read', 'npp_hr', 'body_run_pass'],
     # Mutant at npp_bv1.
     'theorem npp_bv1 (s : MSt) : Eq Nat (sregs (nppBV s) one) (sregs s one)', 'theorem npp_bv1 (s : MSt) : Eq Nat (sregs (nppBV s) one) (sregs s two)', 'npp_bv1'),
    ('NativePassRun', ['npr_fr_p', 'npr_fr_w', 'npr_if_nil', 'npr_if_cons', 'image_frame', 'npr_hr4', 'has_record', 'npr_rse', 'npr_ec_safe', 'npr_ok26', 'npr_ok12', 'npr_te_run', 'npr_t_enc', 'npr_t_mem', 'npr_t_two', 'npr_t_ten', 'npr_t_12', 'npr_t_end', 'terminal', 'npr_enc_len', 'assemble_length', 'fm_at_split', 'npr_rwz', 'npr_rwnz', 'npr_bm', 'npr_br', 'npr_b1', 'npr_brr', 'npr_b2', 'npr_b26', 'npr_b1012', 'npr_b10', 'npr_b12', 'npr_img_eq', 'npr_e10', 'npr_conv', 'npr_e0', 'npr_xp', 'npr_sep', 'npr_space', 'npr_count', 'npr_flag', 'npr_sepL', 'npr_hu', 'npr_rest', 'npr_nz', 'npr_trav', 'traverse', 'npr_at_frame', 'written', 'npr_il_nil', 'npr_sepA', 'npr_put_x', 'npr_ilt_c', 'npr_ilw_c', 'npr_ilh_c', 'image_layout', 'npr_start_len', 'npr_rr', 'ready', 'npr_w_mem', 'npr_w_1', 'npr_w_2', 'npr_w_26', 'npr_w_12', 'npr_w_10', 'npr_w_8', 'npr_sb', 'setup', 'npr_mul_mono', 'npr_cnt0', 'npr_cnt', 'pass_runs'],
     # Mutant at pass_runs.
     '(ok : nprAll C) (fits : Le (ilen C) maxRecords) (s : MSt)', '(ok : nprAll C) (fits : Le maxRecords (ilen C)) (s : MSt)', 'pass_runs'),
    ('NativeRejectAcc', ['nra_and_l', 'nra_and_r', 'nra_and_i', 'nra_z', 'nra_intro', 'nra_f0', 'nra_l3', 'nra_f1', 'nra_f2', 'nra_l2s', 'nra_l2z', 'nra_f3', 'nra_f4', 'nra_f5', 'nra_fwd', 'nra_tr', 'nra_bwd', 'accepted_iff', 'nra_rec', 'nra_stop', 'nra_good', 'nra_nil', 'classify'],
     # Mutant at accepted_iff.
     'theorem accepted_iff (op a b c : Nat) : Iff (Holds (nrjAcc op a b c)) (NraG op a b c) :=', 'theorem accepted_iff (op a b c : Nat) : Iff (Holds (nrjAcc op a b c)) (NraG op b a c) :=', 'accepted_iff'),
    ('NativeLiteralExpandRounded', ['nlr_k', 'nlr_h', 'nlr_63', 'nlr_m', 'nlr_rs', 'expand_eq'],
     # Mutant at expand_eq.
     'theorem expand_eq (rd n : Nat) (hd : Le rd nf26) (hn : Lt n r6W) :', 'theorem expand_eq (rd n : Nat) (hd : Le nf26 rd) (hn : Lt n r6W) :', 'expand_eq'),
    ('NativePassLink', ['np_loop_ok', 'np_pass_emits', 'generated', 'linked', 'far', 'pass_runs_far', 'npf_sep', 'npf_space', 'npf_code', 'pass_run'],
     # Mutant at np_loop_ok.
     'fun (g : SyGen) => sc_bind_ok a sa ha (fun (p : Prod Unit Stmt) => syEmit (npLoopStmt r', 'fun (g : SyGen) => sc_bind_ok a sa ha (fun (p : Prod Unit Stmt) => syEmit (npLoopStmt (succ r)', 'np_loop_ok'),
    ('S1LayoutDef', ['s1_def_ex'],
     # Mutant at s1_def_ex.
     'theorem s1_def_ex : Eq Nat s1E17 (succ w16) :=', 'theorem s1_def_ex : Eq Nat s1E17 w16 :=', 's1_def_ex'),
    ('S1HandoffDef', ['np_def_ex'],
     # Mutant at np_def_ex.
     'theorem np_def_ex : Eq Nat npElf (add npTable s1IN) :=', 'theorem np_def_ex : Eq Nat npElf (add npTable) :=', 'np_def_ex'),
    ('PList', ['List', 'Option', 'length', 'append', 'map', 'filter', 'flatMap', 'all', 'any', 'Mem', 'eraseDups', 'mem_append', 'mem_map', 'mem_filter', 'mem_flatMap', 'all_true', 'mem_eraseDups', 'ex_eraseDups', 'ex_flatMap', 'ex_filter', 'ex_all', 'ex_snd'],
     # Mutant at mem_filter.
     'pick (List A) (p x) (consL A x r) r',
     'pick (List A) (p x) (consL A x r) (consL A x r)',
     'mem_filter'),
    ('FrontSyntax', ['fs_ex1', 'fs_ex2', 'fs_none_some', 'fs_app_assoc', 'fs_app_nil', 'fs_a3', 'fs_a4', 'fs_tok_app', 'fs_fin_lex', 'fs_rd1_inv', 'fs_ob_inv', 'fs_pick_inv', 'fs_cons_step', 'fs_nums', 'fs_enc4', 'fs_len_asm', 'fs_zs', 'fs_inj4', 'fs_rep4_inj', 'fs_nleq_sound', 'fs_tok_nums', 'fs_tp_some', 'fs_case_li', 'fs_case_ld', 'fs_case_st', 'fs_case_iadd', 'fs_case_isub', 'fs_case_fence', 'fs_case_seq', 'fs_case_ifz', 'fs_case_while', 'fs_asm_k', 'fs_asm_out', 'fs_case_asm', 'fs_tok_parse', 'fs_parse_inv', 'fs_fin_lex_parse', 'fs_ex1_fin'],
     # Mutant at fs_case_li.
     '  (cons zero (cons zero nil)) (cons zero (cons one nil)) (cons zero (cons two nil))',
     '  (cons zero (cons one nil)) (cons zero (cons one nil)) (cons zero (cons two nil))',
     'fs_case_li'),
    ('FrontMachine', ['fm_ev_mk', 'fm_ifz_ev', 'fm_lf', 'runs_lf', 'runs_seq', 'runs_loop', 'fm_upd_hit', 'fm_lt_ne', 'fm_upd_miss', 'fm_lt_succ', 'fm_lt_self', 'fm_succ_add', 'fm_at_app', 'fm_emit_step', 'fm_emit', 'fm_rep_mk', 'fm_fr_mk', 'fm_fr_trans', 'fm_lt_add', 'fm_q_app', 'fm_out_app', 'fm_kwz_le', 'fm_kwcode_mk', 'fm_kwcode', 'fm_same_sym', 'fm_isz_add', 'fm_isz_nz', 'fm_sub0_le', 'fm_isz_sub', 'fm_isz_rng', 'fm_and_leb', 'fm_eqt', 'fm_fr_eq', 'fm_chp_trans', 'fm_chain_step', 'fm_chain', 'fm_find_try', 'fm_find_all', 'fm_out_mq', 'fm_mq_sa', 'fm_zm', 'fm_nopad_mq', 'fm_pad_mq', 'fm_isz_yes', 'fm_app_nil', 'fm_fr_below', 'fm_chp_mk', 'fm_flush_pad', 'fm_flush_nopad', 'fm_flush_core', 'fm_flush_none', 'fm_flush_some', 'fm_flush', 'fm_mul_add', 'fm_ten', 'fm_digit', 'fm_fr_refl', 'fm_body_no', 'fm_body_yes', 'fm_body'],
     # Mutant at fm_flush_core.
     '(sseq (fmLi fmNine zero) (sseq (fmSt two fmNine)',
     '(sseq (fmLi fmNine one) (sseq (fmSt two fmNine)',
     'fm_flush_core'),
    ('Rv64Sem', ['rsteps_refl', 'rsteps_step', 'rsteps_trans_r', 'rsteps_trans', 'rsteps_cast', 'rsteps_one', 'next_seq_m', 'next_seq', 'r6get_mid', 'fetchR_mid', 'r6app_assoc', 'r6len_app', 'run_seq_g', 'run_seq', 'set_mem', 'set_nz', 'rd_nz', 'set_x', 'set_rd_self', 'execLF_append', 'execL_append', 'wr_nat', 'exec_add_rd', 'r6_ex_exec_add', 'r6_ex_x0', 'r6_ex_sltu', 'r6_ex_and', 'r6_ex_run'],
     # Mutant at r6_ex_sltu.
     '(rsrd t b)) one zero))',
     '(rsrd t b)) zero one))',
     'r6_ex_sltu'),
    ('Rv64Sx', ['r6and_intro', 'inb_of_fits', 'fits_of_inb', 'sx_range_neg', 'sx_range', 'zcp_selfm', 'sx_cong', 'r6W_split', 'r6hD', 'zcp_W_D', 'sext_range', 'sext_cong', 'sext_dep', 'fits32_inb', 'wr_cong', 'wr_zcp', 'r6_ex_sx', 'r6_ex_sxr', 'r6_ex_inb'],
     # Mutant at r6and_intro.
     '(fun (u : Holds x) (v : Holds yes) => hy)',
     '(fun (u : Holds yes) (v : Holds yes) => hy)',
     'r6and_intro'),
    ('Rv64Li', ['r6funext', 'set_set', 'g_sum', 'g_lo0', 'g_scale', 'g_hilo', 'r6and_l', 'r6and_r', 'r6zeqb0', 'wr_sx', 'r6pick_split', 'r6_set2', 'li_case1', 'li_c2y', 'li_c2n', 'li_case2p', 'li_case2', 'li_c3y', 'li_c3n', 'li_c3opt', 'li_c3tail', 'li_case3', 'liS_exec', 'neg_bound', 'tos_gen', 'li_exec', 'r6_ex_li_small', 'r6_ex_li_big'],
     # Mutant at g_lo0.
     '(e : Eq Nat plo mlo) : ZCP d pP mP (add pP plo) (add mP mlo) :=',
     '(e : Eq Nat plo mlo) : ZCP d pP mP (add pP mlo) (add mP plo) :=',
     'g_lo0'),
    ('NativeEncodingLeaf', ['ne_upd_ne', 'ne_add_cong', 'ne_dbl_code', 'ne_dbl_r8', 'ne_dbl_frame', 'ne_dbl_mem', 'ne_dbl_straight', 'ne_field_code', 'ne_field_run', 'ne_field_frame', 'ne_field_straight', 'ne_fields_code', 'ne_value_frame', 'ne_reassoc', 'ne_fields_run', 'ne_fields_straight', 'ne_word_code', 'ne_value_upd7', 'ne_word_run'],
     # Mutant at ne_dbl_code.
     '=> sseq r (sbasic (iadd eight eight eight))',
     '=> sseq r (sbasic (iadd eight eight seven))',
     'ne_dbl_code'),
    ('Rv64Enc', ['lor00', 'lor_fuel', 'peel', 'htail_dec', 'itype_dec', 'rtype_dec', 'div_pow_lt', 'stype_val', 'stype_dec', 'itype_int_dec', 'stype_int_dec', 'addi_dec', 'add_dec', 'reg_rtype', 'reg_itype', 'reg_stype', 'reg_addi', 'reg_add', 'reg_bits_neg', 'div_div', 'shr_shr', 'sF3_shift', 'sRs1_shift', 'dImm_shift', 'dF7_shift', 'rtype_dec_shift'],
     # Mutant at peel.
     'theorem peel (w T r : Nat) (hr : Lt r (pow2 w))',
     'theorem peel (w T r : Nat) (hr : Lt r (pow2 (succ w)))',
     'peel'),
    ('Rv64Lower', ['rl_o111', 'rl_o115', 'addiw_dec', 'slli_dec', 'ld_dec', 'sd_dec', 'sub_dec', 'sltu_dec', 'and_dec', 'lui_val', 'lui_dec', 'sfence_op', 'reg_encode_lower_add', 'reg_encode_ld', 'reg_liW', 'divu_dec', 'remu_dec', 'btype_n', 'jtype_n', 'andM_lt', 'btype_dec', 'jtype_dec'],
     # Mutant at lui_val.
     'theorem lui_val (rd : Nat) (i : Int) (hd : Lt rd (pow2 five))',
     'theorem lui_val (rd : Nat) (i : Int) (hd : Lt rd (pow2 six))',
     'lui_val'),
    ('NativeProof', ['np_2048', 'np_pmono', 'np_lt64', 'np_lt63', 'np_low_li', 'np_nfP', 'np_enc_li_st', 'np_enc_li', 'np_hex', 'np_fld', 'np_ck', 'np_word', 'np_cons', 'np_nil', 'np_reg', 'np_low_add', 'np_enc_add_st', 'np_itype', 'np_low_sub', 'np_lt4', 'np_lt3_3', 'np_lt7_3', 'np_lt51', 'np_lt19', 'np_lt32', 'np_rshape', 'np_rword', 'np_lt0_7', 'np_lt32_7', 'np_r5', 'np_sw1', 'np_sw2', 'np_sw4', 'np_m12', 'np_w3a', 'np_w3g', 'np_w3b', 'np_w3c', 'np_sw3', 'np_enc_sub_st', 'np_ishape', 'np_iword', 'np_lt3_12', 'np_b3', 'np_lt1_3', 'np_lt3_7', 'np_lt35', 'np_lt3_5', 'np_slli', 'np_addgp', 'np_ldw', 'np_sd_b', 'np_sd_d', 'np_sd_l', 'np_sdr', 'np_sdw', 'np_fencew', 'np_low_ld', 'np_low_st', 'np_enc_ld_st', 'np_enc_st_st', 'np_tc_intro', 'np_tc_fence', 'np_tc_li', 'np_tc_add', 'np_tc_sub', 'np_tc_ld', 'np_tc_st', 'template_correct', 'np_ex_ld', 'np_ex_fence'],
     # Mutant at np_ex_ld.
     'def npExB : Basic := ld two three',
     'def npExB : Basic := ld (succ nc26) three',
     'np_ex_ld'),
    ('NativeRuntimeLeaf', ['nr_ok2', 'nr_ok7', 'nr_ok8', 'nr_ok9', 'nr_valid', 'emitChunk_code', 'emitChunks_code', 'fields_frame', 'fields_mem', 'word_frame', 'word_mem', 'nr_b27', 'nr_b28', 'emitChunk_frame', 'emitChunk_cursor', 'emitChunk_mem', 'value_frame', 'encoded_agree', 'encoded_frame', 'nr_rm', 'nr_rc', 'nr_rf', 'nr_step_mem', 'nr_step_cur', 'nr_step_fr', 'emitChunks_run', 'emitChunks_straight', 'nr_ok_i', 'nr_tt', 'nr_ifz0', 'nr_ifzS', 'nr_ifz', 'nr_be_b', 'nr_be_s', 'nr_be_i', 'nr_be_w', 'nr_be_a', 'brun_eval', 'nr_sb_b', 'nr_sb_s', 'nr_sb_i', 'nr_sb_w', 'nr_sb_a', 'straight_brun', 'brun_chunks', 'reject_code', 'bounded_code', 'canonical_code', 'three_code', 'two_code', 'dec_code', 'fence_code', 'li_code', 't5_code', 't4_code', 't3_code', 't2_code', 't1_code', 'dispatch_code', 'nr_a3_reg', 'nr_vi_cons', 'value_in', 'nr_ei_cons', 'encoded_in', 'nr_k3', 'nr_k8', 'nr_k9', 'nr_keep_i', 'nr_pre_m', 'nr_pre_r', 'nr_pre_refl', 'nr_pre_upd', 'nr_pre_li9', 'nr_pre_sub8', 'nr_pre_sub3', 'nr_kp1', 'nr_kp2', 'nr_kp4', 'nr_kp5', 'nr_kp6', 'nr_kp10', 'nr_kp12', 'nr_ok1', 'nr_ok10', 'nr_ok12', 'nr_a3_pre', 'nr_w3', 'nr_keepf', 'nr_final_s', 'chunk_final', 'nr_not_y', 'nr_not_n', 'nr_not', 'nr_or_y', 'nr_or_n', 'nr_or', 'nr_ok_of', 'nr_in_of', 'nr_fs_cons', 'nr_fs_nil', 'nr_fs_of', 'nr_cs_cons', 'nr_cs_nil', 'nr_cs_of', 'nr_cs_safe', 'nr_cs_uses', 'nr_tpl_li', 'nr_tpl_add', 'nr_tpl_sub', 'nr_tpl_ld', 'nr_tpl_st', 'nr_tpl_fence', 'nr_snz0', 'nr_snzS', 'nr_sel_nz', 'tr_z', 'tr_nz', 'nr_nz_succ', 'nr_subpos', 'tr_bounded', 'nr_pre_bs', 'nr_le_tr', 'nr_z_tr', 'three_run', 'two_run', 'li_run', 'fence_run', 'nr_rd3', 'nr_rd4', 'nr_rd5', 'nr_rd6', 'nr_rd_a3', 'nr_le_eq', 'nr_pre_e1', 'nr_pre_d', 'dr_li', 'dr_add', 'dr_sub', 'nr_pre_e2', 'nr_pre_e3', 'nr_pre_e4', 'nr_path3', 'nr_path4', 'nr_path5', 'dr_ld', 'dr_st', 'dr_fence', 'dr_ldw', 'dr_stw', 'dispatch_run', 'nr_a1', 'nr_ldc', 'read_code', 'read_run', 'nr_ro_rest', 'nr_ro_ready', 'nr_emits_gen', 'nr_ne_l', 'nr_ne_r', 'nr_upd_miss', 'nr_fr_ne', 'nr_fr_step', 'nr_fr_cons', 'writeWords_frame', 'nr_wap_cons', 'writeWords_append', 'encoded_length'],
     # Mutant at nr_fr_ne.
     '(fun (l : Lt a p) => nr_ne_l a p l)',
     '(fun (l : Lt a p) => nr_ne_r a p l)',
     'nr_fr_ne'),
    ('NativeLoopExitLeaf', ['nle_len', 'nle_pos', 'nle_end', 'nle_h', 'nle_bz', 'nle_t', 'nle_j2', 'nle_jf', 'nle_r', 'nle_d', 'nle_jb', 'loop_exit', 'loop_enter', 'loop_iteration', 'nle_nat', 'nle_cost', 'nle_ev', 'nle_m_basic', 'nle_m_seq', 'nle_m_ifz', 'nle_m_ifnz', 'nle_m_asm', 'nle_m_wz', 'nle_m_wnz', 'loop_simulation'],
     # Mutant at nle_cost.
     'mk (succ n) zero zero (succ n) zero',
     'mk (succ n) zero zero n zero',
     'nle_cost'),
    ('NativePassCorrect', ['np_literal_spec', 'pass_correct'],
     # Mutant at np_literal_spec.
     '(sregs s four) nc26', '(sregs s five) nc26', 'np_literal_spec'),
    ('NativeEncoding', ['ne_pack_code', 'ne_pack_gen', 'ne_pack_run', 'ne_pack_straight', 'ne_pack_exec', 'ne_word_gen', 'ne_word_exec', 'ne_ex_word', 'ne_ex_word_run'],
     # Mutant at ne_ex_word.
     'Eq Nat (add five (neValue neExSt neExFs)) neEx21)',
     'Eq Nat (add six (neValue neExSt neExFs)) neEx21)',
     'ne_ex_word'),
    ('NativeRuntime', ['safe_nil', 'nr_b29', 'nr_b92', 'nr_sf_cons', 'nr_sc_cons', 'nr_ok4', 'nr_ok5', 'nr_ex_safe', 'nr_ex_run', 'nr_and_yes', 'nr_sr_b', 'nr_sr_s', 'nr_sr_i', 'nr_sr_w', 'nr_sr_a', 'straight_branching', 'dispatch_branching', 'nr_ex_sup', 'nr_ex_ready', 'nr_ex_dispatch', 'record_code', 'record_branching', 'nr_out_tr', 'nr_rec_tr', 'record_run', 'record_exec', 'nr_ex_rec_gen', 'dec_ok', 'body_code', 'codegen_code', 'body_branching', 'nr_ex_codegen_gen', 'dec_mem', 'dec_r1', 'dec_r2', 'dec_r12', 'dec_r10', 'nr_body_tr', 'nr_brun_seq', 'body_eq', 'body_run', 'nr_il', 'nr_lt4', 'nr_hr_congr', 'nr_ag_tail', 'nr_icc_cons', 'input_congr', 'nr_apart_fr', 'input_write', 'nr_ex_frame', 'nr_ex_wap', 'nr_ex_enc'],
     # Mutant at nr_b29.
     'nr_b29 : Eq Bit (beq two fmNine) no',
     'nr_b29 : Eq Bit (beq two two) no',
     'nr_b29'),
    ('NativeLoopExit', ['np_loop_compile', 'loop_correct', 'nle_far_run', 'nle_same', 'nle_move', 'loop_equiv', 'nle_ex_exit', 'nle_ex_sim'],
     # Mutant at nle_ex_exit.
     'nleS0 (costAdd brC brC) :=',
     'nleS0 (costAdd brC (costAdd brC brC)) :=',
     'nle_ex_exit'),
    ('Rv64LowLeaf', ['r6_ex_sub'],
     # Mutant at r6_ex_sub.
     '(r6cons (rsub five six seven) (r6cons (raddi four four (negSucc zero)) (r61 (rand five five four)))))) :=',
     '(r6cons (rsub six six seven) (r6cons (raddi four four (negSucc zero)) (r61 (rand five five four)))))) :=',
     'r6_ex_sub'),
    ('Rv64Low', ['r6_liS_small', 'r6_lf_cons', 'r6_ex_fits5', 'r6_ex_liS', 'r6_ex_lowerB_li', 'r6_ex_li', 'r6_ex_bz', 'r6_ex_reg'],
     # Mutant at r6_ex_bz.
     'rlok (r61 (rbeq q zero o))',
     'rlok (r61 (rbeq q zero (ofNat zero)))',
     'r6_ex_bz'),
    ('NativePassCorrectEx', ['npx_ok', 'npx_fits', 'npx_rd', 'npx_input', 'npx_len', 'npx_out'],
     # Mutant at npx_rd.
     '(npx_pick B L i) (npx_off B i)',
     '(npx_off B i) (npx_pick B L i)',
     'npx_rd'),
    ('zzReflB',
     ['brep_cnt'],
     # butterfly P4b mutant.
     'brep_n0 x (cntN x) h', 'brep_n1 x (cntN x) h',
     'brep_cnt'),
    ('zzAsn',
     ['drop_sound'],
     # butterfly P4b mutant.
     'pick AL (neq d r) ih (alCons r k ih)', 'pick AL (neq d r) (alCons r k ih) ih',
     'drop_sound'),
    ('zzInv',
     ['inv_steps'],
     # butterfly P4b mutant.
     'k (e (Keeps I) hi ip)', 'k (e (Keeps I) hi (k ip))',
     'inv_steps'),
    ('zzDec',
     ['row_li'],
     # butterfly P4b mutant.
     'Holds (neq o k0) -> SameI i (ibasic (li (cntN a) (cntN b)))', 'Holds (neq o k0) -> SameI i (ibasic (li (cntN b) (cntN a)))',
     'row_li'),
    ('ValLink',
     ['fok'],
     # butterfly P4b mutant.
     '(neq c nz) yes yes (neq c nz)', 'yes yes yes (neq c nz)',
     'fok'),
    ('zzEnt',
     ['ov_is'],
     # butterfly P4b mutant.
     '(fun (q : OV) => Bit) no', '(fun (q : OV) => Bit) yes',
     'ov_is'),
    ('zzTr',
     ['tr_sound'],
     # butterfly P4b mutant.
     '(drop a e) (drop a e) e', '(drop a e) e e',
     'tr_sound'),
    ('zzCell',
     ['cell_cl'],
     # butterfly P4b mutant.
     '(ih (addN o w1))) l', '(ih o)) l',
     'cell_cl'),
    ('zzTab',
     ['tgt_sound'],
     # butterfly P4b mutant.
     '(pick Bit (P j) (ent src e) yes) ih) U', '(pick Bit (P j) yes yes) ih) U',
     'tgt_sound'),
    ('zzNode',
     ['node_row'],
     # butterfly P4b mutant.
     '(fwdC T j kLd a b c)', '(fwdC T j kSt a b c)',
     'node_row'),
    ('zzInvCL',
     ['rows_ok'],
     # butterfly P4b mutant.
     '(ih (nadd j k1))) l', '(ih j)) l',
     'rows_ok'),
    ('zzSound',
     ['wEq_sound'],
     # butterfly P4b mutant.
     'ih v t (fun (x : Wn) => P (wnE x)) p', 'ih v t (fun (x : Wn) => P (wnO x)) p',
     'wEq_sound'),
    ('zzReflN',
     ['rAnd'],
     # butterfly P4b mutant.
     'rbRec (fun (x : RB) => RB) b rbF a', 'rbRec (fun (x : RB) => RB) b one1 a',
     'rAnd'),
    ('zzAl',
     ['rowsA_ok'],
     # butterfly P4b mutant.
     '(ih u (nadd j k1) (addN o w1)', '(ih u j (addN o w1)',
     'rowsA_ok'),
    ('zzPar',
     ['ph_core'],
     # butterfly P4b mutant.
     '(Eq Nat (succ m) (succ m)) (@eq_refl Bit yes)', '(Eq Nat (succ m) (succ m)) (@eq_refl Bit no)',
     'ph_core'),
    ('zzTrie',
     ['rowsT_ok'],
     # butterfly P4b mutant.
     '(ih u (nadd j k1) (addN o w1)', '(ih u j (addN o w1)',
     'rowsT_ok'),
    ('zzRel',
     ['addR_sound'],
     # butterfly P4b mutant.
     'pick QL (neq d a) (rdrop d e) (qlCons d a k (rdrop d e))', 'pick QL (neq d a) (qlCons d a k (rdrop d e)) (qlCons d a k (rdrop d e))',
     'addR_sound'),
    ('zzMemW',
     ['st_memat'],
     # butterfly P4b mutant.
     'MSat (mlCons a nz k mlNil) (execB', 'MSat (mlCons a n1 k mlNil) (execB',
     'st_memat'),
    ('ValNat',
     ['set_mem_nat'],
     # butterfly P4b mutant.
     '(dec_word a k ha hk) hv', '(dec_word v k hv hk) hv',
     'set_mem_nat'),
    ('ValMemSt',
     ['keepA_sound'],
     # butterfly P4b mutant.
     '(pick ML (neq c nz) ih (mlCons q c k ih)) ih)', '(mlCons q c k ih) ih)',
     'keepA_sound'),
    ('ValWin',
     ['win_bump'],
     # butterfly P4b mutant.
     'h p v hp0 hv0 n hn0 i ci l hi', 'h p v hp0 hv0 n hn0 i ci lt hi',
     'win_bump'),
    ('ValCombo',
     ['addRx_sound'],
     # butterfly P4b mutant.
     '(cc k) (res_count b x s an hx0)', '(cc k) (res_count a x s an hx0)',
     'addRx_sound'),
    ('ValEq',
     ['veq_diff'],
     # butterfly P4b mutant.
     '(veq_le b a ha (veq_zero_sub b a v sv ev))', '(veq_le b a hb (veq_zero_sub b a v sv ev))',
     'veq_diff'),
    ('ValLd',
     ['cell_win'],
     # butterfly P4b mutant.
     '(nat_add_comm P (cntN c1) hP (cc c1)', '(nat_add_comm P (cntN c2) hP (cc c2)',
     'cell_win'),
    ('ValLL',
     ['ldrop_sound'],
     # butterfly P4b mutant.
     '(ld1_keep e w d b c s nd nb', '(ld1_keep e w d b c s nd nd',
     'ldrop_sound'),
    ('ValLT',
     ['trL_sound'],
     # butterfly P4b mutant.
     '(lstore_sound (regs s (cntN x)) (regs s (cntN y))', '(lstore_sound (regs s (cntN y)) (regs s (cntN x))',
     'trL_sound'),
    ('ValDom',
     ['entC_sound'],
     # butterfly P4b mutant.
     '(lEnt_sound l l2 s', '(lEnt_sound l2 l s',
     'entC_sound'),
    ('ValTrie',
     ['zC_sound'],
     # butterfly P4b mutant.
     'q m l (zW r w))', 'q m l w)',
     'zC_sound'),
    ('ValLe',
     ['leF_sound'],
     # butterfly P4b mutant.
     'r (shr a) (shr b) (maj (low a) (notB (low b)) c))', 'r (shr a) (shr b) (maj (low a) (low b) c))',
     'leF_sound'),
    ('ValBnd',
     ['nzg_sound'],
     # butterfly P4b mutant.
     '(fun (k : N) => wLt y k ih) (look x a)) ih)', '(fun (k : N) => wLt x k ih) (look x a)) ih)',
     'nzg_sound'),
    ('ValTab',
     ['id21'],
     # butterfly P4b mutant.
     'e (fun (c : Count) => NonzeroN (predN c)) (fun (v : VoidP) => v) X', 'e (fun (c : Count) => NonzeroN c) (fun (v : VoidP) => v) X',
     'id21'),
    ('ValBits',
     ['bits_st1'],
     # butterfly P4b mutant.
     '(hv : ResultW (regs s rs) k) =>', '(hv : ResultW (regs s rs) y) =>',
     'bits_st1'),
    ('ValDiv8',
     ['div8v'],
     # butterfly P4b mutant.
     'k (succ q) zero holds_yes', 'k q zero holds_yes',
     'div8v'),
    ('ValTabD',
     ['TSel'],
     # butterfly P4b mutant.
     'def TSel : Count -> Count -> Count -> Prop :=', 'def TSel : Count -> Count -> Count -> Bit :=',
     'TSel'),
    ('ValWF',
     ['tab_keep'],
     # butterfly P4b mutant.
     '  forall (n : Count), ResultW (regs s J) n -> TabP (TSel T) B (addN n D) s', '  forall (n : Count), ResultW (regs s B) n -> TabP (TSel T) B (addN n D) s',
     'tab_keep'),
    ('ValLoop',
     ['bit_nz'],
     # butterfly P4b mutant.
     '(bsel3_out J X Y K (h J X Y K hj hx hy hk)) (hn Y hy))', '(bsel3_out J X Y K (h J X Y K hj hx hy hk)) (hn X hx))',
     'bit_nz'),
    ('ValLoopC',
     ['bpC_sound'],
     # butterfly P4b mutant.
     '(bpW x z a w2 w) w2))) c0', '(bpW z x a w2 w) w2))) c0',
     'bpC_sound'),
    ('ValLoopS',
     ['stTW_sound'],
     # butterfly tabst mutant: store extend.
     '  pick WFL (extQ x y w tbv bv jv ddv) (wTab tbv bv jv k1 u)', '  pick WFL (extQ x y w tbv bv jv ddv) (wTab tbv bv jv (n0 k1) u)',
     'stTW_sound'),
    ('MailWordImage',
     ['wi_encode_length'],
     # butterfly P4b mutant.
     '(wiPut eight (bitNat (Words_turn w)) bsNil)', '(wiPut seven (bitNat (Words_turn w)) bsNil)',
     'wi_encode_length'),
    ('MailSlotLayout',
     ['sl_encode_length'],
     # butterfly P4b mutant.
     '(slFit slotCap (slPayload s))))', '(slFit (add slotCap slThree) (slPayload s))))',
     'sl_encode_length'),
    ('MailDeviceImage',
     ['de_drop_words'],
     # butterfly P4b mutant.
     'bsApp (wiEncode (Dev_words d)) (bsApp (slEncode (Dev_a d)) (slEncode (Dev_b d)))', 'bsApp (wiEncode (Dev_words d)) (bsApp (slEncode (Dev_b d)) (slEncode (Dev_a d)))',
     'de_drop_words'),
    ('MailImageWitness',
     ['mi_image1'],
     # butterfly P4b mutant.
     'def miImage1 : BS := (bsCons (n0 (n0 (n0 (n0 (n0 (n0 (n1 (n1 nz))))))))', 'def miImage1 : BS := (bsCons (n1 (n0 (n0 (n0 (n0 (n0 (n1 (n1 nz))))))))',
     'mi_image1'),
    ('MailForce',
     ['mf_put'],
     # butterfly P4b mutant.
     'pick Dev i (dev (Dev_words d) (Dev_a d) v) (dev (Dev_words d) v (Dev_b d))', 'pick Dev i (dev (Dev_words d) v (Dev_b d)) (dev (Dev_words d) (Dev_a d) v)',
     'mf_put'),
    ('ValBytes',
     ['vb_lit'],
     # butterfly P4b mutant.
     'def vbLE : N := n1 (n0 (n0 (n1 (n0 (n1 (n1 (n1 (n0 (n0 (n1 (n1 (n1 (n1 nz)))))))))))))', 'def vbLE : N := n0 (n0 (n1 (n1 (n1 (n1 (n0 (n0 (n1 (n0 (n0 (n1 (n0 (n1 (n1 (n1 nz)))))))))))))))',
     'vb_lit'),
    ('MailWordDecode',
     ['mw_L8'],
     # butterfly P4b mutant.
     'words a1 a2 a3 a4 a5 a6 a7 (eqN t k1)', 'words a1 a2 a3 a4 a5 a6 a7 (eqN t nz)',
     'mw_L8'),
    ('MailSlotDecode',
     ['sl_cand_disp'],
     # butterfly P4b mutant.
     '(pick OS (eqN g slK2) (osSome (sPending overflow))', '(pick OS (eqN g slK3) (osSome (sPending overflow))',
     'sl_cand_disp'),
    ('MailDeviceDecode',
     ['de_back'],
     # butterfly P4b mutant.
     '(slDecode (slDrop deSlotB bs))\n\ndef DC1', '(slDecode (slDrop slotLen bs))\n\ndef DC1',
     'de_back'),
    ('MailNVal',
     ['nv_nsucc'],
     # butterfly P4b mutant.
     'nv_force (fun (x : N) => nadd x k1)', 'nv_force (fun (x : N) => nadd x nz)',
     'nv_nsucc'),
    ('MailWireVal',
     ['wv_df'],
     # butterfly P4b mutant.
     '(nv_nle s s2 k256 k256 es (veq_refl k256))', '(nv_nle s s2 k256 k255 es (veq_refl k256))',
     'wv_df'),
    ('MailEngineVal',
     ['ev_gstep'],
     # butterfly P4b mutant.
     '(ONSome (byteOf (nadd a k1))) (pick spON (neq o sp_k2)', '(ONSome (byteOf (nadd a k255))) (pick spON (neq o sp_k2)',
     'ev_gstep'),
    ('ValGrow',
     ['ltv_add'],
     # butterfly P4b mutant.
     '(lt_shift v (cntN K) (cntN k) iv (cc K) (cc k) (hl v rv))', '(lt_shift v (cntN K) (cntN k) iv (cc K) (cc k) (hl c hc))',
     'ltv_add'),
    ('MailDispatchVal',
     ['ed_dispatch_eq'],
     # butterfly P4b mutant.
     '(nsubV (Acc_fuel a) len)', '(nsubV (Acc_fuel a) k1)',
     'ed_dispatch_eq'),
    ('MailPollVal',
     ['ep_pC_eq'],
     # butterfly P4b mutant.
     '(Cred_tenant c k1) (t nz) (t k1)) (fun (u : State) => ORSSome (rs r u))', '(Cred_tenant c k1) (t nz) (t nz)) (fun (u : State) => ORSSome (rs r u))',
     'ep_pC_eq'),
    ('MailTickVal',
     ['ek_select_eq'],
     # butterfly P4b mutant.
     '(fun (p : RS) => sR turn p) (attempt s m turn)', '(fun (p : RS) => sR (notB turn) p) (attempt s m turn)',
     'ek_select_eq'),
    ('MailActVal',
     ['dv_submit'],
     # butterfly P4b mutant.
     '(ODevSome (put d i (sPending x))) (fun (y : Input) => ODevNone)', '(ODevSome (put d (notB i) (sPending x))) (fun (y : Input) => ODevNone)',
     'dv_submit'),
    ('MailHistory',
     ['dh_act_fit'],
     # butterfly P4b mutant.
     '(fun (i : Bit) (x : Input) => Holds (slOk (sPending x))) (fun (i : Bit) (n : N) => Truth) Truth ev', '(fun (i : Bit) (x : Input) => Truth) (fun (i : Bit) (n : N) => Truth) Truth ev',
     'dh_act_fit'),
    ('ValQL',
     ['qin_sound'],
     # butterfly P4b mutant.
     '=> pick WFL (neq x qn) ih (pick', '=> pick WFL no ih (pick',
     'qin_sound'),
    ('ValT58C',
     ['tab58_g'],
     # butterfly row-58 table base mutant.
     '(tab64 K w a b j k2 B2 an ra rb sv t2)', '(tab64 K w a b j k2 B1 an ra rb sv t2)',
     'tab58_g'),
    ('ValGeT',
     ['gb58_sound'],
     # butterfly gb58 neq order mutant.
     '(neq_sound j tqP hq (fun (z : Nat) => Rep z o) ro)', '(neq_sound tqP j hq (fun (z : Nat) => Rep z o) ro)',
     'gb58_sound'),
    ('ValGe',
     ['trGB_sound'],
     # butterfly P4b mutant.
     'pick GB (vleq (nadd b n) (geOf x g))', 'pick GB (vleq b (geOf x g))',
     'trGB_sound'),
    ('MyersGates',
     ['mg_l2', 'mg_lnot', 'mg_xh_val', 'mg_ph_val', 'mg_mh_val', 'mg_gate_val', 'mg_pick_val', 'mg_mask_val', 'mg_nagree', 'mg_tab', 'mg_phmh', 'mg_not_free', 'mg_six', 'mg_ex'],
     # mh uses OR instead of AND.
     'def mgMh : Nat := bvAnd mgW mgPv mgXh', 'def mgMh : Nat := bvOr mgW mgPv mgXh',
     'mg_mh_val'),
]

if __name__ == '__main__':
    import sys
    # Optional gate names select a subset for a fast precheck. With no
    # arguments every gate runs, which is what integration requires.
    only = set(sys.argv[1:])
    unknown = only - {g[0] for g in GATES}
    if unknown:
        sys.exit('unknown gates: ' + ' '.join(sorted(unknown)))
    arch.run_gates([g for g in GATES if not only or g[0] in only])
