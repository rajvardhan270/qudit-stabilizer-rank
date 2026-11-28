# Exact Exponential Stabilizer Rank Lower Bounds for Prime-Dimensional Qudits and All Four Qutrit Magic Orbits (`qudit-stabilizer-rank`)

Co-authors: **Gemini 4 Hydrogen** and **Rajvardhan** (synthesized mathematical formalization and verification release).

Zero-`sorry` Lean 4 formalization and mathematical paper isolating unconditional (`[T1]`) characteristic-free tripartite Bravyi–Fattal–Gottesman (BFG) symplectic geometry, exact stabilizer rank and extent witnesses for $|W_3\rangle$ and $|S_3\rangle^{\otimes 2}$, and conditional (`[T3]`) exponential exact stabilizer rank lower bounds $\chi(|M\rangle^{\otimes m}) = p^{\Omega(m)}$ for prime-dimensional qudits—including $|W_3\rangle$ ($\chi(|W_3\rangle) = 2$ vs. $2^{\Omega(m)}$) and all four single-qutrit Clifford magic orbits $|S_3\rangle, |N_3\rangle, |H_3\rangle, |T_3\rangle$ ($3^{\Omega(m)}$).

---

## 1. Epistemic Tiers & Scope

Every result is strictly partitioned so downstream readers can audit what depends only on Lean/Mathlib vs. OpenAI's November 24, 2026 preprint:

- **`[T1]` Unconditional (Lean + Mathlib only, axioms `[propext, Classical.choice, Quot.sound]`):**
  - Characteristic-free alternating even-rank theorem (`even_finrank_range_of_isAlt`) and exact tripartite BFG Lagrangian identities ($g_{AB} = g_{BC} = g_{CA} = g$, $S_A = m_{AB} + m_{CA} + g$, and $m_{AB} + m_{BC} + m_{CA} + \frac{3}{2}g = \frac{1}{2}(S_A + S_B + S_C) \le \frac{1}{2}(n_A + n_B + n_C)$) over arbitrary fields, instantiated explicitly for `ZMod 2`, `ZMod 3`, `[Fact p.Prime] → ZMod p`, and `StdPhaseSpace (ZMod p) n`.
  - Euclidean vs. general metric Fermat–Torricelli separation $\sqrt{3} > 3/2$ (`fermat_torricelli_gap`) with an explicit 4-point complete CAT(0) metric tree (`Tripod4`, `tripod4_attains_three_halves`) saturating $3/2$—serving as an obstruction showing 3-point CAT(0) inequalities alone cannot beat $3/2$ and motivating Liu–Zhou's 4-party dummy-midpoint construction (`Corollary 3.4`).
  - Exact qubit decomposition $\chi(|W_3\rangle) \le 2$ (`w3_exact_stab_rank_le_two`) and non-root-of-unity witness $\forall m \ne 0, ((3+4i)/5)^m \ne 1$ (`w3_non_root_of_unity`).
  - Exact 2-qutrit stabilizer decomposition $\chi(|S_3\rangle^{\otimes 2}) \le 2$ (`s3_sq_exact_stab_rank_le_two`, crediting F. Labib & V. Russo, *Stabilizer rank bounds for magic-state orbits*, `arXiv:2605.28586`), dual stabilizer fidelity bound $\max_{\sigma \in \mathrm{Stab}_1(3)} |\langle\sigma|S_3\rangle|^2 \le 1/2$ (`s3_max_stab_overlap_le_half`), extent non-multiplicativity $\xi(|S_3\rangle^{\otimes 2}) \le 3 < 4 \le \xi(|S_3\rangle)^2$ (`s3_extent_strict_non_multiplicative`), exact non-stabilizer proofs for all four single-qutrit magic orbits (`s3_not_stabilizer`, `n3_not_stabilizer`, `h3_not_stabilizer`, `t3_not_stabilizer`), and explicit verification of the $F_3|S_3\rangle = i|S_3\rangle$ trap (`fourier3_S3_eq`).
  - Closure of both qubit and qutrit stabilizer states under suffix computational-basis projections (`isQubitStabilizer_proj_suffix`, `isQutritStabilizer_proj_suffix`) and safe copy-count monotonicity (`quditTensorPow_proj_decomp`) projecting onto an explicit nonzero basis coordinate $\langle b | \psi \rangle \ne 0$ (`w3_nonzero_entry` at $|001\rangle$, `s3_nonzero_entry` at $|1\rangle$, and `n3_nonzero_entry`, `h3_nonzero_entry`, `t3_nonzero_entry` at $|0\rangle$, avoiding $|0\rangle$ where $\langle 0|S_3\rangle = 0$ and $\langle 000|W_3\rangle = 0$).
- **`[T3]` Axiomatized Euclidean-Star Bridge (`EuclideanStarAxioms` + `QuditBFGPlatform` + `ZariskiDenseCliffordGadgets`):**
  - Encapsulates the unformalized Nov 24, 2026 OpenAI preprint (*Euclidean geometry in the asymptotic spectrum of tensors*): Euclidean prices on the unit triangle $\Delta_3$ (`Theorem 1.1`, `Theorem 5.3`), ordinary-sum subadditivity (`Eq. (2.3)`), Zariski closure of price sublevels (`Lemma 2.1`), and strict star-extension gap $\exists \varepsilon > 0,\, g_{\mathrm{Euc}}(1,1,1) \ge 3/2 + \varepsilon$ via Liu–Zhou's 4-party dummy-midpoint construction (`Theorem 3.1(2)` + `Corollary 3.4` CAT(0) midpoint uniqueness, without claiming $\ge \sqrt{3}$ in arbitrary CAT(0) spaces since `Tripod4` is a complete CAT(0) tree attaining $3/2$), alongside BFG local Clifford price equivalence.
  - Takes Zariski density over the union of all finite-$c$-copy postselected Clifford gadgets (`1 ≤ c` inside `ZariskiDenseCliffordGadgets`), extracting a finite witness $(c_0, G_0)$ via `Lemma 2.1` and proving `bfg_price_ceiling`, `star_gap_exceeds_stabilizer_ceiling`, `exact_stab_rank_exp_lower_bound`, and the orbit corollaries for $|W_3\rangle$ and $|S_3\rangle, |N_3\rangle, |H_3\rangle, |T_3\rangle$ for **exact stabilizer rank** $\chi$ (not approximate $\chi_\delta$).

> **Prior-Work Credits & Scope Note:** Following Liu–Zhou (`hexagon:2611.01073v1`, Nov 2026) who established $2^{\Omega(m)}$ for single-qubit $|T\rangle^{\otimes m}$, and F. Labib–V. Russo (`arXiv:2605.28586`, May 2026, *Stabilizer rank bounds for magic-state orbits*) who analyzed the four qutrit magic orbits (`|S_3\rangle, |N_3\rangle, |H_3\rangle, |T_3\rangle`) giving $\Omega(m/\log m)$ lower bounds and $\chi(|S_3\rangle^{\otimes 2}) = 2$ while noting an obstruction at $|S_3\rangle$, our new contributions are: (1) the `[T1]` characteristic-free Lean 4 BFG and suffix-projection formalization for arbitrary prime $p$, (2) the `[T3]` upgrade to $3^{\Omega(m)}$ for $|H_3\rangle, |N_3\rangle, |T_3\rangle$ and resolution of Labib–Russo's $|S_3\rangle$ obstruction with the first exponential bound $\chi(|S_3\rangle^{\otimes m}) = 3^{\Omega(m)}$ via two-copy gadget reduction $(F_3 \otimes \langle 0|)\,\mathrm{SUM}_{1\to 2}(|S_3\rangle \otimes |S_3\rangle) = -\frac{1}{\sqrt{2}}X^2|N_3\rangle$, (3) strict extent non-multiplicativity $\xi(|S_3\rangle^{\otimes 2}) \le 3 < 4 \le \xi(|S_3\rangle)^2$, and (4) the `[T1]`/`[T3]` separation $\chi(|W_3\rangle) = 2$ vs. $\chi(|W_3\rangle^{\otimes m}) = 2^{\Omega(m)}$.

---

## 2. File Map

| Path | Role | Tier |
| :--- | :--- | :--- |
| [SymplecticCore.lean](lean/QuditStabilizerRank/SymplecticCore.lean) | Characteristic-free alternating even-rank theorems (`even_finrank_range_of_isAlt`, `two_dvd_finrank_range_of_isAlt`) | `[T1]` |
| [FermatTorricelli.lean](lean/QuditStabilizerRank/FermatTorricelli.lean) | Euclidean vs. general metric Fermat–Torricelli gap $\sqrt{3} > 3/2$ and 4-point tripod `Tripod4` witness | `[T1]` |
| [TripartiteBFG.lean](lean/QuditStabilizerRank/TripartiteBFG.lean) | General-field tripartite BFG Lagrangian identities (`ghz_counts_eq`, `entropy_identities`, `tripartite_bfg_std_zmod` over `ZMod 2`, `ZMod 3`, `ZMod p`) | `[T1]` |
| [SmallWitnesses.lean](lean/QuditStabilizerRank/SmallWitnesses.lean) | $\|W_3\rangle$ (`χ ≤ 2`, non-root-of-unity), $\|S_3\rangle^{\otimes 2}$ 2-term decomposition & extent non-multiplicativity (`3 < 4`), all 4 qutrit orbit non-stabilizer proofs, $F_3\|S_3\rangle = i\|S_3\rangle$ | `[T1]` |
| [StabilizerProjection.lean](lean/QuditStabilizerRank/StabilizerProjection.lean) | Explicit nonzero-coordinate witnesses (`w3`/`s3`/`n3`/`h3`/`t3_nonzero_entry`), suffix basis-projection stabilizer closure (`isQubitStabilizer_proj_suffix`, `isQutritStabilizer_proj_suffix`), copy-count monotonicity (`quditTensorPow_proj_decomp`) | `[T1]` |
| [EuclideanStarBridge.lean](lean/QuditStabilizerRank/EuclideanStarBridge.lean) | Explicit `EuclideanStarAxioms` & `QuditBFGPlatform` interface, existential-$c$ `ZariskiDenseCliffordGadgets`, `bfg_price_ceiling`, `star_gap_exceeds_stabilizer_ceiling`, general $p^{\Omega(n)}$ theorem & orbit corollaries | `[T1]`/`[T3]` |
| [QuditStabilizerRank.lean](lean/QuditStabilizerRank.lean) | Root import module and `#print axioms` audit across all 45 exported declarations | `[T1]`/`[T3]` |
| [paper.tex](release/paper.tex) | Full LaTeX manuscript with Lean declaration tables & algebraic Zariski proofs | Publication |
| [paper.md](release/paper.md) | GitHub-friendly Markdown manuscript | Publication |
| [AUDIT_LOG.md](release/AUDIT_LOG.md) | Adversarial audit log, hygiene checks, and verbatim `build.ps1` / `#print axioms` transcript | Verification |

---

## 3. Quick-Start Verification (Lean `4.33.0-rc2`, Pinned Mathlib)

Do **not** run `lake update`; the build is pinned to `lean/lean-toolchain` (`leanprover/lean4:v4.33.0-rc2`) and `lean/lake-manifest.json` (Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`).

```bash
cd lean
lake exe cache get && lake build QuditStabilizerRank && lake env lean QuditStabilizerRank.lean
```

*(Optional Windows shortcut when working inside the multi-project workspace that already built Mathlib under `../../graph-spectrum/lean/.lake/packages`: run `powershell -ExecutionPolicy Bypass -File lean\build.ps1`.)*
