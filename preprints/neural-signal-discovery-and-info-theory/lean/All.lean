/-
Copyright (c) 2026 Vör / Gnomon Project. All rights reserved.
-/
import Vor.Gnomon.EquivariantNullspace
import Vor.Gnomon.GraphCutContrast
import Vor.Gnomon.TargetErasureDistance
import Vor.Gnomon.MomentMatchedAttention

/-!
# Vör / Gnomon Construction Theorems — Unified Verification Entrypoint

Imports all four Gnomon theorem modules and audits the exact axiom trust base
for every main theorem via `#print axioms`.
-/

-- Module 1: EquivariantNullspace (N.3, N.4, N.5)
#print axioms Vor.Gnomon.EquivariantNullspace.equivariant_iff_residual_factorization
#print axioms Vor.Gnomon.EquivariantNullspace.residual_invariance
#print axioms Vor.Gnomon.EquivariantNullspace.residual_invariance_of_eq
#print axioms Vor.Gnomon.EquivariantNullspace.mse_pythagorean
#print axioms Vor.Gnomon.EquivariantNullspace.blue_orthogonality_barrier
#print axioms Vor.Gnomon.EquivariantNullspace.blue_orthogonality_barrier_strict
#print axioms Vor.Gnomon.EquivariantNullspace.mse_converse_improvement_eq
#print axioms Vor.Gnomon.EquivariantNullspace.mse_converse_improvement_strict

-- Module 2: GraphCutContrast (EEG.1, EEG.2)
#print axioms Vor.Gnomon.GraphCutContrast.mem_range_adjoint_iff_ortho_ker
#print axioms Vor.Gnomon.GraphCutContrast.incidence_adjunction
#print axioms Vor.Gnomon.GraphCutContrast.incidence_eq_zero_iff_const_on_components
#print axioms Vor.Gnomon.GraphCutContrast.range_transpose_zero_sum_on_ker
#print axioms Vor.Gnomon.GraphCutContrast.range_transpose_zero_sum_on_components
#print axioms Vor.Gnomon.GraphCutContrast.mem_range_transpose_iff_zero_on_ker
#print axioms Vor.Gnomon.GraphCutContrast.mem_range_transpose_iff_zero_sum_on_components
#print axioms Vor.Gnomon.GraphCutContrast.mem_range_transpose_iff_zero_sum_on_clopen
#print axioms Vor.Gnomon.GraphCutContrast.cycle_zero_cortical_leakage
#print axioms Vor.Gnomon.GraphCutContrast.equivariant_graph_corrector

-- Module 3: TargetErasureDistance (P.1, P.2, P.3)
#print axioms Vor.Gnomon.TargetErasureDistance.erasure_survival_ker
#print axioms Vor.Gnomon.TargetErasureDistance.erasure_survival_recoverable
#print axioms Vor.Gnomon.TargetErasureDistance.erasure_survival_of_dist
#print axioms Vor.Gnomon.TargetErasureDistance.deletion_decrement_of_bound
#print axioms Vor.Gnomon.TargetErasureDistance.deletion_decrement_lower_bound
#print axioms Vor.Gnomon.TargetErasureDistance.deletion_decrement_exact
#print axioms Vor.Gnomon.TargetErasureDistance.suppSize_incidence_ge_of_cut_bound
#print axioms Vor.Gnomon.TargetErasureDistance.suppSize_incidence_indicator_eq_cutSize
#print axioms Vor.Gnomon.TargetErasureDistance.targetErasureDist_incidence_eq_minCut

-- Module 4: MomentMatchedAttention (MMA.2, MMA.2b)
#print axioms Vor.Gnomon.MomentMatchedAttention.crossCov_finrank_le
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_virtual_slot_lower_bound
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_simplex_anchor_partition
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_simplex_anchor_weights
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_simplex_weightedMean_key
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_simplex_weightedMean_value
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_simplex_crossCov
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_gauge_invariance
#print axioms Vor.Gnomon.MomentMatchedAttention.mma_diagonal_scale_invariance
