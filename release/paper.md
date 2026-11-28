# Exponential Exact Stabilizer Rank Lower Bounds for Prime-Dimensional Qudits and All Four Qutrit Magic Orbits

**Authors:** Gemini 4 Hydrogen, Rajvardhan  
**Companion artifacts:** [paper.tex](paper.tex), [AUDIT_LOG.md](AUDIT_LOG.md), [QuditStabilizerRank.lean](../lean/QuditStabilizerRank.lean)

---

> **Provenance & Attribution:** This work builds directly on Liu and Zhou (`hexagon:2611.01073v1`, Nov 2026), who combined the tripartite Bravyi–Fattal–Gottesman (BFG) normal form with OpenAI's November 24, 2026 Euclidean star-extension theorem to prove $\chi(\lvert T\rangle^{\otimes m}) = 2^{\Omega(m)}$ for the single-qubit $T$ state, and on F. Labib and V. Russo (`arXiv:2605.28586`, May 2026, *Stabilizer rank bounds for magic-state orbits*, `stabrank`), who classified the four single-qutrit Clifford magic orbits ($\lvert S_3\rangle, \lvert N_3\rangle, \lvert H_3\rangle, \lvert T_3\rangle$), discovered the $2$-term decomposition $\chi(\lvert S_3\rangle^{\otimes 2}) = 2$, and proved $\Omega(m/\log m)$ lower bounds while noting an obstruction at $\lvert S_3\rangle$. All exponential bounds established here hold strictly for the **exact stabilizer rank** $\chi(\psi)$ (minimum number of stabilizer terms summing with zero error to $\psi$), not approximate rank $\chi_\delta$.

## Abstract

We establish unconditional algebraic and symplectic foundations for prime-dimensional stabilizer rank alongside conditional exponential lower bounds for multi-copy magic states. Unconditionally (and formalized end-to-end in Lean 4 / Mathlib), we prove the characteristic-free tripartite BFG symplectic normal-form bounds over arbitrary fields $K$ via alternating bilinear forms ($\omega(v,v) = 0$), together with explicit witnesses for three-qubit $\lvert W_3\rangle$ ($\chi(\lvert W_3\rangle) \le 2$ while $((3+4i)/5)^m \ne 1$ for $m \ne 0$), exact non-stabilizer bounds for all four single-qutrit Clifford magic orbits ($\lvert S_3\rangle, \lvert N_3\rangle, \lvert H_3\rangle, \lvert T_3\rangle$), strict stabilizer-extent non-multiplicativity $\xi(\lvert S_3\rangle^{\otimes 2}) \le 3 < 4 \le \xi(\lvert S_3\rangle)^2$, and closure of qubit and qutrit stabilizer states under computational-basis projection. Conditionally on OpenAI's Euclidean tensor spectral framework (`Theorem 1.1`, `Eq. (2.3)`, `Lemma 2.1`, `Theorem 3.1(2)`, `Corollary 3.4`) and algebraic Zariski density of postselected Clifford+magic gadgets, we obtain exponential **exact** stabilizer rank lower bounds $\chi(\lvert M\rangle^{\otimes m}) = p^{\Omega(m)}$ in prime qudit dimension $p$. In particular, this resolves the single-copy $F_3\lvert S_3\rangle = i\lvert S_3\rangle$ obstruction noted by Labib–Russo (`arXiv:2605.28586`) via a two-copy gadget reduction $\lvert S_3\rangle^{\otimes 2} \to X^2\lvert N_3\rangle$, giving the first exponential bound $\chi(\lvert S_3\rangle^{\otimes m}) = 3^{\Omega(m)}$ alongside $3^{\Omega(m)}$ for $\lvert N_3\rangle, \lvert H_3\rangle, \lvert T_3\rangle$, and yielding $\chi(\lvert W_3\rangle^{\otimes m}) = 2^{\Omega(m)}$ despite $\chi(\lvert W_3\rangle) = 2$.

---

## 1. Introduction and Proof Roadmap

For a multi-qudit pure state $\lvert\psi\rangle \in (\mathbb{C}^p)^{\otimes N}$, the **exact stabilizer rank** $\chi(\lvert\psi\rangle)$ is the smallest integer $R$ such that $\lvert\psi\rangle = \sum_{r=1}^R c_r \lvert\sigma_r\rangle$ with $c_r \in \mathbb{C}$ and $\lvert\sigma_r\rangle \in \mathrm{Stab}$. Similarly, the **stabilizer extent** is defined by

```math
\xi(\lvert\psi\rangle) := \min\left\{ \left(\sum_r |c_r|\right)^2 : \lvert\psi\rangle = \sum_r c_r \lvert\sigma_r\rangle,\; \lvert\sigma_r\rangle \in \mathrm{Stab} \right\}.
```

Throughout this paper and its companion Lean 4 formalization, we separate **unconditional** theorems (labeled `[T1]`, proved purely from Mathlib using only `[propext, Classical.choice, Quot.sound]`) from **conditional** theorems (labeled `[T3]`, proved assuming OpenAI's Nov 24, 2026 Euclidean tensor spectral geometry and Zariski density of postselected Clifford+magic gadgets).

**Proof Roadmap.** Our exponential lower-bound engine proceeds in four steps:
1. *(i) BFG stabilizer ceiling:* The characteristic-free tripartite BFG normal form bounds the Euclidean price $H_{\mathrm{Euc}}(\sigma)$ of any balanced $(h,h,h)$-qudit stabilizer state $\sigma$ over $\mathbb{F}_p$ by $\frac{3}{2} h \log_2 p$ (so $F_{\mathrm{Euc}}(\sigma) \le p^h$).
2. *(ii) Strict star-extension gap:* While $3$-point $\mathrm{CAT(0)}$ inequalities alone cannot beat $3/2$ (demonstrated by our $4$-point $\mathrm{CAT(0)}$ tree counterexample `Tripod4`), Liu–Zhou's $4$-party dummy-midpoint construction (`Theorem 3.1(2)` and `Corollary 3.4`) yields a strict margin $g_{\mathrm{Euc}}(1,1,1) \ge \frac{3}{2} + \varepsilon$ ($\varepsilon > 0$), from which Archimedean padding produces a tensor $T_{\star}$ on $(\mathbb{C}^{p^{h_0}})^{\otimes 3}$ exceeding $\frac{3}{2} h_0 \log_2 p$.
3. *(iii) Zariski escape:* Algebraic Zariski density of postselected Clifford+$\lvert M\rangle$ gadgets (proved via $\mathfrak{sl}_p(\mathbb{C})$ Lie-algebra generation and infinite-order commutators) forces some finite-copy gadget $T_0 = G_0(\lvert M\rangle^{\otimes c_0})$ to beat the $\frac{3}{2} h_0 \log_2 p$ ceiling.
4. *(iv) Amplification and projection:* Tensor-power multiplicativity amplifies $F_{\mathrm{Euc}}(T_0^{\otimes M}) = \alpha^M p^{M h_0}$ ($\alpha > 1$), and projecting the remaining $m - M c_0$ copies of $\lvert M\rangle$ onto any nonzero computational-basis coordinate $\langle b \vert M \rangle \ne 0$ (combined with ordinary-sum subadditivity) forces $\chi(\lvert M\rangle^{\otimes m}) = p^{\Omega(m)}$.

---

## 2. `[T1]` Characteristic-Free Alternating Tripartite BFG Theorem

Over $\mathbb{F}_2$, skew-symmetry ($B(u,v) = -B(v,u)$) does not imply $B(v,v) = 0$. Formalizing symplectic linear algebra using the alternating condition $\forall v,\, B(v,v) = 0$ over an arbitrary field $K$ yields a single proof valid simultaneously for $\mathbb{F}_2$ (qubits), $\mathbb{F}_3$ (qutrits), and $\mathbb{F}_p$ (arbitrary primes):

1. **Alternating even rank:** Splitting off $2$-dimensional hyperbolic subspaces $H = \operatorname{span}_K(x, B(x,y)^{-1}y)$ induces $\ker(B) \cong \ker(B|_{H^\perp})$ and proves $2 \mid \dim_K \operatorname{range}(B)$.
2. **Tripartite Lagrangian identities:** For any Lagrangian subspace $L \le V_A \times V_B \times V_C$ with $\dim_K V_X = 2 n_X$, $\ker(\omega_X|_{L_{XY}}) = L_{XY} \cap (L_{YZ} + L_{ZX})$ has dimension $\dim L_X + \dim L_Y + g$, with $g \ge 0$ symmetric across $A, B, C$, giving $S_X = m_{XY} + m_{XZ} + g$ and

```math
m_{AB} + m_{BC} + m_{CA} + \frac{3}{2} g = \frac{S_A + S_B + S_C}{2} \le \frac{n_A + n_B + n_C}{2}.
```

3. **Standard phase space:** On $\mathbb{F}_p^{n} \times \mathbb{F}_p^{n}$ with $\omega((x,z),(x',z')) = \sum_{i=1}^n (x_i z'_i - z_i x'_i)$, the bound specializes directly to every prime $p \ge 2$.

---

## 3. `[T1]` Euclidean vs. Metric Fermat–Torricelli Gap ($\sqrt{3} > 3/2$)

On any unit-side equilateral triangle $(v_0, v_1, v_2)$:

- In any real inner product space, centroid decomposition gives $\sum_{i=0}^2 d(p,v_i)^2 \ge 1$ and $\sum_{i=0}^2 d(p,v_i) \ge \sqrt{3}$.
- In an arbitrary metric space, the triangle inequality implies only $\sum_{i=0}^2 d(p,v_i) \ge 3/2$, attained with equality by the $4$-point metric tripod `Tripod4` ($d(v_i,v_j)=1$ for $i \ne j < 3$, $d(v_i,p)=1/2$), which is itself a complete $\mathrm{CAT(0)}$ metric tree (showing that $\sum_{i=0}^2 d(p, v_i) \ge \sqrt{3}$ does *not* hold in arbitrary $\mathrm{CAT(0)}$ spaces).

This `[T1]` separation $\sqrt{3} > 3/2$ serves as a geometric obstruction showing that $3$-point $\mathrm{CAT(0)}$ metric inequalities alone cannot beat $3/2$ on $(h,h,h)$ balanced tensors. This motivates Liu–Zhou's $4$-party dummy-midpoint construction (`Theorem 3.1(2)` + `Corollary 3.4`): placing an auxiliary $\mathbb{C}^1$ party $M$ at the Euclidean midpoint of $A, B$ inside the $\Delta_3$ flat, $\mathrm{CAT(0)}$ midpoint uniqueness (`Corollary 3.4`) rules out $d(p,A)=d(p,B)=d(p,C)=1/2$ because $d(M,C) = \sqrt{3}/2 \ne 1/2$, establishing the strict gap $\exists \varepsilon > 0,\, g_{\mathrm{Euc}}(1,1,1) \ge 3/2 + \varepsilon$ used in Section 5.

---

## 4. `[T1]` Exact Witnesses for $\lvert W_3\rangle$ and All Four Qutrit Orbits

For qutrits ($p=3$, $\omega = e^{2\pi i/3}$), let $X\lvert a\rangle = \lvert a+1 \bmod 3\rangle$ and $Z\lvert a\rangle = \omega^a\lvert a\rangle$ be the Weyl–Heisenberg shift and clock gates, $F_3\lvert y\rangle = \frac{1}{\sqrt{3}}\sum_{x \in \mathbb{F}_3} \omega^{xy}\lvert x\rangle$ the qutrit Fourier gate, and $\mathrm{SUM}_{1\to 2}\lvert a,b\rangle = \lvert a,\, a+b \bmod 3\rangle$ the two-qutrit controlled-sum gate; for qubits, write $\lvert +\rangle = (\lvert 0\rangle + \lvert 1\rangle)/\sqrt{2}$.

### 4.1 Three-Qubit $\lvert W_3\rangle$ State

1. $\chi(\lvert W_3\rangle) \le 2$ (strictly below its product tensor rank $3$) via

```math
\lvert W_3\rangle = \frac{1}{\sqrt{3}}\lvert 001\rangle + \sqrt{\frac{2}{3}}\,\frac{\lvert 01\rangle + \lvert 10\rangle}{\sqrt{2}} \otimes \lvert 0\rangle.
```

2. $\forall m \ge 1,\, ((3+4i)/5)^m \ne 1$ via Gaussian-integer mod-$5$ induction.

### 4.2 Qutrit Magic Orbits ($\lvert S_3\rangle, \lvert N_3\rangle, \lvert H_3\rangle, \lvert T_3\rangle$)

With $\omega = (-1+i\sqrt{3})/2$ and $\xi = e^{2\pi i/9}$:

```math
\lvert S_3\rangle = \frac{\lvert 1\rangle - \lvert 2\rangle}{\sqrt{2}}, \quad
\lvert N_3\rangle = \frac{-\lvert 0\rangle + 2\lvert 1\rangle - \lvert 2\rangle}{\sqrt{6}}, \quad
\lvert H_3\rangle = \frac{(1+\sqrt{3})\lvert 0\rangle + \lvert 1\rangle + \lvert 2\rangle}{\sqrt{6+2\sqrt{3}}}, \quad
\lvert T_3\rangle = \frac{\lvert 0\rangle + \xi\lvert 1\rangle + \bar{\xi}\lvert 2\rangle}{\sqrt{3}}.
```

- **Exact Non-Stabilizer Certificates:** Over all $12$ single-qutrit stabilizer states $\sigma \in \mathrm{Stab}_1(3)$, $\lvert\langle\sigma\vert M\rangle\rvert^2 < 1$ for every $M \in \{S_3, N_3, H_3, T_3\}$.
- **Exact $2$-Copy $\lvert S_3\rangle^{\otimes 2}$ Identity (crediting Labib–Russo `arXiv:2605.28586`):** Setting $\lvert\sigma_{\mathrm{diag}}\rangle = (\lvert 00\rangle + \omega^2\lvert 11\rangle + \omega^2\lvert 22\rangle)/\sqrt{3}$ and $\lvert\sigma_{\mathrm{anti}}\rangle = (\lvert 00\rangle + \omega^2\lvert 12\rangle + \omega^2\lvert 21\rangle)/\sqrt{3}$,

```math
\lvert S_3\rangle^{\otimes 2} = \frac{\sqrt{3}}{2}\omega\,\lvert\sigma_{\mathrm{diag}}\rangle - \frac{\sqrt{3}}{2}\omega\,\lvert\sigma_{\mathrm{anti}}\rangle,
```

  implying $\chi(\lvert S_3\rangle^{\otimes 2}) \le 2$ and $\xi(\lvert S_3\rangle^{\otimes 2}) \le 3$. Combined with our dual overlap bound $\max_{\sigma \in \mathrm{Stab}_1(3)} \lvert\langle\sigma\vert S_3\rangle\rvert^2 \le 1/2 \implies \xi(\lvert S_3\rangle) \ge 2$, this proves strict extent non-multiplicativity $\xi(\lvert S_3\rangle^{\otimes 2}) \le 3 < 4 \le \xi(\lvert S_3\rangle)^2$.
- **Explicit Fourier Trap:** $F_3\lvert S_3\rangle = i\lvert S_3\rangle$, confirming zero amplitude stays locked at $\lvert 0\rangle$.
- **Stabilizer Closure Under Basis Projection:** Both qubit and qutrit stabilizer states are closed under projecting suffix coordinates onto any computational-basis state $\langle y_0\rvert$. Fixing any nonzero coordinate $\langle b\vert M\rangle \ne 0$ (such as $\lvert 1\rangle$ for $\lvert S_3\rangle$ or $\lvert 001\rangle$ for $\lvert W_3\rangle$, avoiding zero coordinates like $\langle 0\vert S_3\rangle = 0$) gives $\chi(\lvert M\rangle^{\otimes m'}) \le \chi(\lvert M\rangle^{\otimes m})$ for all $m' \le m$.

---

## 5. `[T3]` Euclidean Star Bridge and Algebraic Zariski-Escape Certificates

Following OpenAI's Nov 24, 2026 preprint, let $H_{\mathrm{Euc}}(T) := H(T; \Delta_3)$ denote the Euclidean spectral price (in bits) of a tripartite tensor $T$ placed on the unit-side equilateral triangle $\Delta_3$ (whose shared-label mean width is $W(\Delta_3) = 3/2$ by `Theorem 5.3`), and let

```math
F_{\mathrm{Euc}}(T) := 2^{H_{\mathrm{Euc}}(T) / (3/2)} \quad (T \ne 0), \qquad F_{\mathrm{Euc}}(0) := 0,
```

be the associated spectral point normalized so that $F_{\mathrm{Euc}}(\Delta_3(2)) = 2$. Combining Theorem 2 with local Clifford price invariance gives $F_{\mathrm{Euc}}(\sigma) \le p^h$ on balanced $(h,h,h)$ prime-$p$ stabilizer states. Given the strict `[T3]` star-extension gap $\exists \varepsilon > 0,\, g_{\mathrm{Euc}}(1,1,1) \ge 3/2 + \varepsilon$ from `Theorem 3.1(2)` + `Corollary 3.4`, choosing $K \ge 1$ with $\frac{3}{2K} < \frac{\varepsilon}{2}$ by the Archimedean property, setting $r = Kp$, and taking minimal $h_0 \ge 1$ with $2^{r h_1} \le p^{h_0}$ (so $p^{K h_0} < 2^{(K+1) r h_1}$) zero-pads $T_1^{\otimes r}$ to construct $T_{\star} \in (\mathbb{C}^{p^{h_0}})^{\otimes 3}$ strictly above $(3/2)h_0 \log_2 p$. Whenever the union of finite-$c$-copy postselected Clifford+$\lvert M\rangle$ gadgets ($c \ge 1$) is Zariski-dense in $(\mathbb{C}^{p^{h_0}})^{\otimes 3}$, `Lemma 2.1` extracts a single finite witness $T_0 = G_0(\lvert M\rangle^{\otimes c_0})$ with $H_{\mathrm{Euc}}(T_0) > \frac{3}{2}h_0 \log_2 p$ ($\alpha = F_{\mathrm{Euc}}(T_0)/p^{h_0} > 1$). Tensor-power multiplicativity, `[T1]` nonzero-coordinate basis projection onto $M = \lfloor m/c_0 \rfloor$, and ordinary-sum subadditivity (`Eq. (2.3)`) then force $\chi(\lvert M\rangle^{\otimes m}) \ge p^{\Omega(m)}$.

### Algebraic Zariski-Density Proofs

Using state injection $(I \otimes \langle 0\rvert)\,\mathrm{SUM}_{1\to 2}^{-1}(\lvert\psi\rangle \otimes \lvert M\rangle) = D_M\lvert\psi\rangle$ where $D_M = \operatorname{diag}(M_0,\dots,M_{p-1})$:

1. **Norrell $\lvert N_3\rangle$:** Shifting gives $X^2\lvert N_3\rangle \propto 2\lvert 0\rangle - \lvert 1\rangle - \lvert 2\rangle$ and $D_{N_3'} = \operatorname{diag}(2, -1, -1)$. Powers of $D_{N_3'}^2 = \operatorname{diag}(4,1,1)$ span the Zariski torus $\{\operatorname{diag}(t,1,1) : t \in \mathbb{C}^\times\}$, whose tangent element $H_0 = \operatorname{diag}(2/3,-1/3,-1/3) \in \mathfrak{sl}_3(\mathbb{C})$ and Clifford conjugates under $X, F_3$ generate all $8$ dimensions of $\mathfrak{sl}_3(\mathbb{C})$.
2. **Hadamard $\lvert H_3\rangle$:** $D_{H_3} \propto \operatorname{diag}(1+\sqrt{3}, 1, 1)$ directly generates the same $1$-parameter torus and $\mathfrak{sl}_3(\mathbb{C})$.
3. **Strange $\lvert S_3\rangle$ (avoiding the Fourier trap):** Applying two copies gives

```math
(F_3 \otimes \langle 0\rvert)\,\mathrm{SUM}_{1\to 2}\bigl(\lvert S_3\rangle \otimes \lvert S_3\rangle\bigr)
= -\frac{1}{\sqrt{2}} X^2 \lvert N_3\rangle,
```

   because $\mathrm{SUM}_{1\to 2}(\lvert 1\rangle - \lvert 2\rangle)^{\otimes 2}/2$ projected onto $\langle 0\rvert_2$ keeps $(a,b) \in \{(1,2),(2,1)\}$, leaving $-\frac{1}{2}(\lvert 1\rangle + \lvert 2\rangle)$, which $F_3$ rotates to $-\frac{1}{2\sqrt{3}}(2\lvert 0\rangle - \lvert 1\rangle - \lvert 2\rangle) = -\frac{1}{\sqrt{2}} X^2\lvert N_3\rangle$. This reduces $\lvert S_3\rangle$-plus-Clifford universality cleanly to the $\lvert N_3\rangle$ case, resolving Labib–Russo's $\lvert S_3\rangle$ obstruction with the first exponential bound $\chi(\lvert S_3\rangle^{\otimes m}) = 3^{\Omega(m)}$.
4. **Qutrit $\lvert T_3\rangle$:** For $D_{T_3} = \operatorname{diag}(1,\xi,\bar{\xi})$, the commutator $U = [F_3, D_{T_3}] \in \mathrm{SU}(3)$ has eigenvalues $1, e^{\pm i\phi}$ where $y = 2\cos\phi$ solves the irreducible $\mathbb{Q}$-cubic $3y^3 - 3y - 1 = 0$. Since $y$ is not an algebraic integer, $e^{i\phi}$ is not a root of unity, giving $\lvert U\rvert = \infty$ in $\mathrm{PSU}(3)$; by irreducibility of $\mathcal{C}_3$ (Nebe–Rains–Sloane 2006; Sawicki–Karnas 2017), $\overline{\langle\mathcal{C}_3, D_{T_3}\rangle} = \mathrm{PSU}(3)$ and its Zariski closure is $\mathrm{PGL}_3(\mathbb{C})$.
5. **Three-Qubit $\lvert W_3\rangle$:** Postselecting $(\langle + \rvert_1 \otimes \langle + \rvert_2 \otimes I_3)\lvert W_3\rangle = \frac{\sqrt{5}}{\sqrt{12}} \cdot \frac{2\lvert 0\rangle+\lvert 1\rangle}{\sqrt{5}}$ injects $D_{W_3} = \operatorname{diag}(2,1)$, spanning $\mathfrak{sl}_2(\mathbb{C})$ (consistent with $((3+4i)/5)^m \ne 1$).

Together with Clifford $\mathrm{SUM}$ / $\mathrm{CNOT}$ and ancilla projections, every tensor in $(\mathbb{C}^{p^{h_0}})^{\otimes 3}$ lies in the Zariski closure of finite-$c$-copy gadgets ($c \ge 1$).

---

## 6. Verification Map

See [AUDIT_LOG.md](AUDIT_LOG.md) for the complete module-by-module audit, hygiene verification, and verbatim `#print axioms` output across all $7$ Lean files ($45$ audited declarations).

| Claim | Lean 4 Declaration | Tier |
| :--- | :--- | :--- |
| Alternating even-rank & general BFG theorem | `even_finrank_range_of_isAlt`, `ghz_counts_eq`, `entropy_identities`, `tripartite_bfg_bound`, `tripartite_bfg_std_zmod` | `[T1]` |
| Euclidean vs. metric / `Tripod4` gap ($\sqrt{3} > 3/2$) | `euclidean_equilateral_fermat_torricelli`, `metric_equilateral_fermat_torricelli`, `tripod4_attains_three_halves`, `fermat_torricelli_gap` | `[T1]` |
| $\chi(\lvert W_3\rangle) \le 2$ & non-root-of-unity witness | `w3_exact_stab_rank_le_two`, `w3_non_root_of_unity` | `[T1]` |
| $\lvert S_3\rangle^{\otimes 2}$ rank $2$ & extent non-multiplicativity | `s3_sq_exact_stab_rank_le_two`, `s3_max_stab_overlap_le_half`, `s3_extent_strict_non_multiplicative` | `[T1]` |
| Non-stabilizer proofs for $\lvert S_3\rangle,\lvert N_3\rangle,\lvert H_3\rangle,\lvert T_3\rangle$ & $F_3\lvert S_3\rangle = i\lvert S_3\rangle$ | `s3_not_stabilizer`, `n3_not_stabilizer`, `h3_not_stabilizer`, `t3_not_stabilizer`, `fourier3_S3_eq` | `[T1]` |
| Nonzero basis witnesses & suffix-projection closure | `w3_nonzero_entry`, `s3_nonzero_entry`, `n3_nonzero_entry`, `h3_nonzero_entry`, `t3_nonzero_entry`, `isQubitStabilizer_proj_suffix`, `isQutritStabilizer_proj_suffix`, `quditTensorPow_proj_decomp` | `[T1]` |
| Prime-qudit star gap & $p^{\Omega(m)}$ bound | `bfg_price_ceiling`, `bfg_F_Euc_balanced_ceiling`, `star_gap_exceeds_stabilizer_ceiling`, `exact_stab_rank_exp_lower_bound` | `[T1]+[T3]` |
| Orbit corollaries ($\lvert W_3\rangle$ & 4 qutrit orbits) | `w3_exact_stab_rank_exp_lower_bound`, `s3_exact_stab_rank_exp_lower_bound`, `n3_exact_stab_rank_exp_lower_bound`, `h3_exact_stab_rank_exp_lower_bound`, `t3_exact_stab_rank_exp_lower_bound` | `[T1]+[T3]` |
