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
    ('PList',
     ['List', 'Option', 'Prod', 'length', 'append', 'map', 'filter', 'flatMap', 'all', 'any', 'Mem',
      'eraseDups', 'mem_append', 'mem_map', 'mem_filter', 'mem_flatMap', 'all_true', 'mem_eraseDups',
      'ex_eraseDups', 'ex_flatMap', 'ex_filter', 'ex_all', 'ex_snd'],
     # filter keeps rejected elements too.
     'pick (List A) (p x) (consL A x r) r',
     'pick (List A) (p x) (consL A x r) (consL A x r)',
     'mem_filter'),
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
     ['ka_checked', 'ka_propagate', 'ka_gcov', 'guest_prefix', 'ka_rcov', 'reset_prefix',
      'ka_ex_fetch', 'ka_ex_guest', 'ka_ex_reset', 'ka_guest_prefix_min'],
     # The post-load pointer slack moves off the pc after the load.
     '(add (sregs s one) (kaSl (beq m ka8)))',
     '(add (sregs s one) (kaSl (beq m ka9)))',
     'ka_g7'),
    ('BitVec',
     ['bv_map2_tb', 'bv_ext', 'bv_trunc_mod', 'bv_tb_val', 'bv_not_val', 'bv_decide', 'bv_demorgan',
      'bv_shr_val', 'bv_shr_tb', 'bv_extract_val', 'bv_extract_tb', 'bv_shl_val', 'bv_tw_hi', 'bv_tw_lo',
      'bv_concat_val', 'bv_concat_tb', 'bv_extract_concat_lo', 'bv_extract_concat_hi', 'bv_inst_not'],
     # Bitwise not must flip the bit.
     'def bvNotB : Bit -> Bit := fun (a : Bit) => pick Bit a no yes',
     'def bvNotB : Bit -> Bit := fun (a : Bit) => pick Bit a yes yes',
     'bv_beq_sound'),
]

if __name__ == '__main__':
    arch.run_gates(GATES)
