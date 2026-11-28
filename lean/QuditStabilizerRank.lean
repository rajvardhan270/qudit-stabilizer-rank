import QuditStabilizerRank.SymplecticCore
import QuditStabilizerRank.TripartiteBFG
import QuditStabilizerRank.FermatTorricelli
import QuditStabilizerRank.SmallWitnesses
import QuditStabilizerRank.StabilizerProjection
import QuditStabilizerRank.EuclideanStarBridge

/-!
# Qudit Stabilizer Rank & Tripartite BFG Formalization Root

Root entrypoint importing and axiom-auditing all `[T1]` unconditional and `[T3]`
Euclidean-star-bridge results for `qudit-stabilizer-rank`.
-/

-- `[T1]` Unconditional Tripartite BFG Symplectic Formalization & Fermat–Torricelli Gap
#print axioms QuditStabilizerRank.even_finrank_range_of_isAlt
#print axioms QuditStabilizerRank.two_dvd_finrank_range_of_isAlt
#print axioms QuditStabilizerRank.ghz_counts_eq
#print axioms QuditStabilizerRank.entropy_identities
#print axioms QuditStabilizerRank.tripartite_bfg_bound_nat
#print axioms QuditStabilizerRank.tripartite_bfg_bound
#print axioms QuditStabilizerRank.tripartite_bfg_zmod2
#print axioms QuditStabilizerRank.tripartite_bfg_zmod3
#print axioms QuditStabilizerRank.tripartite_bfg_zmod_prime
#print axioms QuditStabilizerRank.tripartite_bfg_std_zmod
#print axioms QuditStabilizerRank.euclidean_equilateral_fermat_torricelli
#print axioms QuditStabilizerRank.metric_equilateral_fermat_torricelli
#print axioms QuditStabilizerRank.tripod4_attains_three_halves
#print axioms QuditStabilizerRank.fermat_torricelli_gap

-- `[T1]` Unconditional Exact Witnesses (`|W_3⟩`, `|S_3⟩^{\otimes 2}`, 4 Qutrit Orbits)
#print axioms QuditStabilizerRank.w3_exact_stab_rank_le_two
#print axioms QuditStabilizerRank.w3_non_root_of_unity
#print axioms QuditStabilizerRank.fourier3_S3_eq
#print axioms QuditStabilizerRank.s3_sq_exact_stab_rank_le_two
#print axioms QuditStabilizerRank.s3_max_stab_overlap_le_half
#print axioms QuditStabilizerRank.s3_extent_ge_two
#print axioms QuditStabilizerRank.s3_sq_extent_le_three
#print axioms QuditStabilizerRank.s3_extent_strict_non_multiplicative
#print axioms QuditStabilizerRank.s3_not_stabilizer
#print axioms QuditStabilizerRank.n3_not_stabilizer
#print axioms QuditStabilizerRank.h3_not_stabilizer
#print axioms QuditStabilizerRank.t3_not_stabilizer
#print axioms QuditStabilizerRank.w3_nonzero_entry
#print axioms QuditStabilizerRank.s3_nonzero_entry
#print axioms QuditStabilizerRank.n3_nonzero_entry
#print axioms QuditStabilizerRank.h3_nonzero_entry
#print axioms QuditStabilizerRank.t3_nonzero_entry
#print axioms QuditStabilizerRank.ketZero_isQubitStabilizer
#print axioms QuditStabilizerRank.ketZero_isQutritStabilizer
#print axioms QuditStabilizerRank.isQubitStabilizer_proj_suffix
#print axioms QuditStabilizerRank.isQutritStabilizer_proj_suffix
#print axioms QuditStabilizerRank.quditTensorPow_proj_decomp

-- `[T1] + [T3]` Euclidean Star-Extension Bridge & Exponential Lower Bounds
#print axioms QuditStabilizerRank.bfg_price_ceiling
#print axioms QuditStabilizerRank.bfg_F_Euc_balanced_ceiling
#print axioms QuditStabilizerRank.star_gap_exceeds_stabilizer_ceiling
#print axioms QuditStabilizerRank.exact_stab_rank_exp_lower_bound
#print axioms QuditStabilizerRank.w3_exact_stab_rank_exp_lower_bound
#print axioms QuditStabilizerRank.s3_exact_stab_rank_exp_lower_bound
#print axioms QuditStabilizerRank.n3_exact_stab_rank_exp_lower_bound
#print axioms QuditStabilizerRank.h3_exact_stab_rank_exp_lower_bound
#print axioms QuditStabilizerRank.t3_exact_stab_rank_exp_lower_bound
