import FixedPolicy
import PolicyReadout
import AdaptiveReadout
import LayerSAT

#print axioms FixedPolicy.Trial.dead_mass
#print axioms FixedPolicy.Trial.mass_unit
#print axioms FixedPolicy.Trial.sparse_unit
#print axioms FixedPolicy.Trial.sparse_bounds
#print axioms FixedPolicy.Trial.sparse_restart
#print axioms FixedPolicy.Trial.sparse_needed
#print axioms FixedPolicy.Trial.greedy_live
#print axioms FixedPolicy.Trial.greedy_iff
#print axioms FixedPolicy.Trial.copy_readout
#print axioms FixedPolicy.Trial.greedy_can_fail
#print axioms FixedPolicy.Trial.history_bound
#print axioms FixedPolicy.Trial.certified_mass
#print axioms FixedPolicy.Votes.fail_step
#print axioms FixedPolicy.Votes.fail_unit
#print axioms FixedPolicy.Votes.fail_floor
#print axioms FixedPolicy.Votes.fail_moment
#print axioms FixedPolicy.Votes.fail_ceiling
#print axioms FixedPolicy.Votes.block_mono
#print axioms FixedPolicy.Votes.block_const
#print axioms FixedPolicy.Votes.blocks_upper
#print axioms FixedPolicy.Votes.blocks_lower
#print axioms FixedPolicy.Votes.enough_votes
#print axioms FixedPolicy.Votes.necessary_votes
#print axioms PolicyReadout.normalized
#print axioms PolicyReadout.weight_succ
#print axioms PolicyReadout.weight_other
#print axioms PolicyReadout.law_eq
#print axioms PolicyReadout.shell
#print axioms PolicyReadout.dominance
#print axioms PolicyReadout.weight_nonneg
#print axioms PolicyReadout.classes
#print axioms PolicyReadout.event
#print axioms PolicyReadout.rounding
#print axioms PolicyReadout.next_floor
#print axioms PolicyReadout.floor_step
#print axioms PolicyReadout.half_path
#print axioms PolicyReadout.rounded_event

#print axioms PolicyReadout.Adaptive.count_bound
#print axioms PolicyReadout.Adaptive.group_path
#print axioms PolicyReadout.Adaptive.ideal_path
#print axioms PolicyReadout.Adaptive.table_path
#print axioms PolicyReadout.Adaptive.ideal_unit
#print axioms PolicyReadout.Adaptive.path_nonneg
#print axioms PolicyReadout.Adaptive.rounded_path
#print axioms PolicyReadout.Adaptive.half_history
#print axioms PolicyReadout.Adaptive.adaptive_event

#print axioms LayerSAT.bad_le
#print axioms LayerSAT.layer_bound
#print axioms LayerSAT.no_conflict
#print axioms LayerSAT.two_class_weight
#print axioms LayerSAT.layer_event
#print axioms LayerSAT.Suffix.compatible
#print axioms LayerSAT.Suffix.step_ok
#print axioms LayerSAT.Suffix.extension
#print axioms LayerSAT.shared_decay
#print axioms LayerSAT.keep_surplus
#print axioms LayerSAT.counted_event
#print axioms LayerSAT.cover_mem
#print axioms LayerSAT.overlap_bound
#print axioms LayerSAT.remaining_bound
