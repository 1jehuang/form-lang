import FormLang
open FormLang
#print axioms FormLang.cost_seq
#print axioms FormLang.Impl.compile_sim
#print axioms FormLang.Impl.optimal_transfer
#print axioms FormLang.Impl.Complete.comp
#print axioms FormLang.Impl.optimal_on_machine
#print axioms FormLang.exec_mono
#print axioms FormLang.bound_preserved
#print axioms FormLang.Tower.optimal_on_machine
#print axioms FormLang.Impl.lowerBound_transfer
#print axioms FormLang.Impl.gap_transfer
#print axioms FormLang.optimal_of_gap_zero
#print axioms FormLang.Impl.complete_of_ops
#print axioms FormLang.potential_bound
#print axioms FormLang.Contract.costClaim
#print axioms FormLang.Example.copyBlocks_optimal_on_machine
#eval (FormLang.cost FormLang.Example.Bulk (FormLang.Example.copyBlocks 5) 0).get .copy
#print axioms FormLang.peak_covers
#print axioms FormLang.no_leak
#print axioms FormLang.Calib.time_add
#print axioms FormLang.Impl.time_compile
#print axioms FormLang.Impl.competitive_transfer
#print axioms FormLang.isolated_cost
