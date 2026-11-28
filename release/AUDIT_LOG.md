# Verification & Adversarial Audit Log (`qudit-stabilizer-rank`)

**Audit Date:** November 28, 2026  
**Lean Toolchain:** `leanprover/lean4:v4.33.0-rc2`  
**Mathlib Revision:** `51e6992efd06126df61a496bebf8f49482a4e129` (pinned in `lean/lake-manifest.json`)

---

## 1. Line-by-Line Module & Mathematical Audit

| Check | Target | Verdict | Details |
| :--- | :--- | :--- | :--- |
| Zero `sorry` / `admit` / raw `axiom` | All 7 Lean files (`QuditStabilizerRank.lean` + 6 modules) | **PASS** | `Select-String -Pattern '\bsorry\b|\badmit\b|^\s*axiom\b'` returned `0` hits. |
| Alternating symplectic hypothesis (`∀ v, B v v = 0`) | `lean/QuditStabilizerRank/SymplecticCore.lean` | **PASS** | Uses `B.IsAlt`, not skew-symmetry, so `even_finrank_range_of_isAlt` and `two_dvd_finrank_range_of_isAlt` apply identically in characteristic `2`, `3`, and every prime `p`. |
| Tripartite BFG identities & standard phase space | `lean/QuditStabilizerRank/TripartiteBFG.lean` | **PASS** | `ghz_counts_eq`, `entropy_identities`, `tripartite_bfg_bound`, `tripartite_bfg_zmod2`, `tripartite_bfg_zmod3`, `tripartite_bfg_zmod_prime`, and `tripartite_bfg_std_zmod` hold with `0` extra hypotheses. |
| Euclidean vs. metric Fermat–Torricelli gap | `lean/QuditStabilizerRank/FermatTorricelli.lean` | **PASS** | `euclidean_equilateral_fermat_torricelli` proves `√3`, `metric_equilateral_fermat_torricelli` proves `3/2`, and `Tripod4` saturates `3/2` (`tripod4_attains_three_halves`), giving `fermat_torricelli_gap : (3/2 : ℝ) < Real.sqrt 3`. |
| Concrete magic witnesses & non-multiplicativity | `lean/QuditStabilizerRank/SmallWitnesses.lean` | **PASS** | Proves `w3_exact_stab_rank_le_two`, `w3_non_root_of_unity`, `fourier3_S3_eq`, `s3_sq_exact_stab_rank_le_two` (crediting Labib–Russo `arXiv:2605.28586`), `s3_max_stab_overlap_le_half`, `s3_extent_strict_non_multiplicative` (`3 < 4`), and `s3/n3/h3/t3_not_stabilizer`. |
| Safe nonzero-basis suffix projection (`[T1]`) | `lean/QuditStabilizerRank/StabilizerProjection.lean` | **PASS** | Proves `isQubitStabilizer_proj_suffix`, `isQutritStabilizer_proj_suffix`, and `quditTensorPow_proj_decomp` projecting onto any nonzero entry `∃ b, ψ b ≠ 0` (`w3_nonzero_entry` at `![0,0,1]`, `s3_nonzero_entry` at `![1]`, and `n3/h3/t3_nonzero_entry` at `![0]`), avoiding zero coordinates like `S3State ![0] = 0`. |
| `[T3]` Euclidean-star scaling & Zariski quantifier fix | `lean/QuditStabilizerRank/EuclideanStarBridge.lean` | **PASS** | Consistent scaling `H_Euc(Δ_3(2)) = 3/2`, `F_Euc(T) = 2^{H_Euc(T)/(3/2)}`, and strict gap `∃ ε > 0, g_Euc(1,1,1) ≥ 3/2 + ε` matching OpenAI Nov 24 `Theorem 1.1`, `Eq. (2.3)`, `Lemma 2.1`, `Theorem 3.1(2)`, `Corollary 3.4` (Liu–Zhou 4-party dummy-midpoint flat), and `Theorem 5.3`, without overclaiming `≥ √3` in arbitrary `CAT(0)` spaces (since `Tripod4` is a complete `CAT(0)` tree attaining `3/2`). Fixed `ZariskiDenseCliffordGadgets` by moving `∃ c` (`1 ≤ c`) inside the gadget set, and decoupled `hproj` into `[T1]`. |
| Citation & manuscript alignment | `README.md`, `release/paper.md`, `release/paper.tex` | **PASS** | Verified `\bibitem{LR26}` (`F.~Labib and V.~Russo, Stabilizer rank bounds for magic-state orbits`), two-copy `|S_3⟩ → X^2 |N_3⟩` resolution of Labib–Russo's `|S_3⟩` obstruction, and Liu–Zhou `Corollary 3.4` dummy-midpoint argument. |
| Path hygiene & relative links | `README.md`, `release/paper.md`, `release/paper.tex`, `release/AUDIT_LOG.md` | **PASS** | Zero absolute workstation paths or `file:` URIs (`LOCAL_PATH_HITS=0`). Cross-workspace dependencies untouched (`euclidean-tensors/`, `graph-spectrum/`, `charslice/`, `nonabelian-dft/`). |

---

## 2. Module Line Counts

| File | Lines | Tier |
| :--- | :---: | :--- |
| `lean/QuditStabilizerRank/SymplecticCore.lean` | 193 | `[T1]` |
| `lean/QuditStabilizerRank/FermatTorricelli.lean` | 219 | `[T1]` |
| `lean/QuditStabilizerRank/TripartiteBFG.lean` | 1,179 | `[T1]` |
| `lean/QuditStabilizerRank/SmallWitnesses.lean` | 1,333 | `[T1]` |
| `lean/QuditStabilizerRank/StabilizerProjection.lean` | 1,184 | `[T1]` |
| `lean/QuditStabilizerRank/EuclideanStarBridge.lean` | 757 | `[T1]+[T3]` |
| `lean/QuditStabilizerRank.lean` | 64 | Root / Axiom Audit |

---

## 3. Verbatim Build & `#print axioms` Output

Executed via `powershell -ExecutionPolicy Bypass -File lean/build.ps1` (exit code `0`, `0` errors, `0` warnings):

```text
[1/7] Compiling QuditStabilizerRank/SymplecticCore.lean...
[2/7] Compiling QuditStabilizerRank/FermatTorricelli.lean...
[3/7] Compiling QuditStabilizerRank/TripartiteBFG.lean...
[4/7] Compiling QuditStabilizerRank/SmallWitnesses.lean...
[5/7] Compiling QuditStabilizerRank/StabilizerProjection.lean...
[6/7] Compiling QuditStabilizerRank/EuclideanStarBridge.lean...
[7/7] Checking QuditStabilizerRank.lean & printing axioms...
'QuditStabilizerRank.even_finrank_range_of_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.two_dvd_finrank_range_of_isAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.ghz_counts_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.entropy_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_bound_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_zmod2' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_zmod3' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_zmod_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripartite_bfg_std_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.euclidean_equilateral_fermat_torricelli' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.metric_equilateral_fermat_torricelli' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.tripod4_attains_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.fermat_torricelli_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.w3_exact_stab_rank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.w3_non_root_of_unity' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.fourier3_S3_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_sq_exact_stab_rank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_max_stab_overlap_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_extent_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_sq_extent_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_extent_strict_non_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_not_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.n3_not_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.h3_not_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.t3_not_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.w3_nonzero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_nonzero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.n3_nonzero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.h3_nonzero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.t3_nonzero_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.ketZero_isQubitStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.ketZero_isQutritStabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.isQubitStabilizer_proj_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.isQutritStabilizer_proj_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.quditTensorPow_proj_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.bfg_price_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.bfg_F_Euc_balanced_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.star_gap_exceeds_stabilizer_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.w3_exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.s3_exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.n3_exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.h3_exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuditStabilizerRank.t3_exact_stab_rank_exp_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
BUILD_SUCCESS
```
