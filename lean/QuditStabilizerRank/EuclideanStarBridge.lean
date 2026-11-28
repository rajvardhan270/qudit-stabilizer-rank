import QuditStabilizerRank.TripartiteBFG
import QuditStabilizerRank.FermatTorricelli
import QuditStabilizerRank.SmallWitnesses
import QuditStabilizerRank.StabilizerProjection
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `[T3]` Euclidean Star-Extension Bridge & Exponential Exact Stabilizer Rank Lower Bounds

This module bridges our `[T1]` unconditional theorems in `TripartiteBFG.lean` and
`SmallWitnesses.lean` with OpenAI's November 24, 2026 preprint
*Euclidean geometry in the asymptotic spectrum of tensors*:
* `Theorem 1.1` & `Theorem 5.3` (Euclidean prices `H_Euc` on the unit-side equilateral triangle
  `Δ_3`, where the shared-label mean width is `W(Δ_3) = 3/2`, and associated spectral point
  `F_Euc(T) = 2^{H_Euc(T) / (3/2)}`),
* `Eq. (2.3)` (ordinary-sum spectral subadditivity `F_Euc(∑ T_i) ≤ ∑ F_Euc(T_i)`),
* `Lemma 2.1` (Zariski closure of sublevel sets `{U : H_Euc(U) ≤ B}`),
* `Theorem 3.1(2)` & `Corollary 3.4` (`Theorem 4.3` CAT(0) midpoint uniqueness applied via
  Liu–Zhou's 4-party dummy-midpoint construction, giving `g_Euc(1, 1, 1) > 3/2`, i.e.
  `∃ ε > 0, g_Euc(1, 1, 1) ≥ 3/2 + ε`; note that general CAT(0) spaces include `Tripod4`,
  which attains `3/2`, so the strict `> 3/2` gap comes from the 4-party flat midpoint).

All unformalized OpenAI results are explicitly quarantined inside `EuclideanStarAxioms`
and `QuditBFGPlatform` (`[T3]`). Everything else—including the rational/natural-number
qudit-dimension embedding `p^{K h_0} < 2^{(K+1) m h_1}`, the combination with `[T1]`
`tripartite_bfg_std_zmod` (`bfg_price_ceiling`), and the exponential lower-bound derivation—
is proved in Lean with `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace QuditStabilizerRank

/-! ## Part 1: Concrete Tripartite Tensors, Tensor Powers & Zariski Closure (`[T1]`) -/

/-- Concrete finite-dimensional tripartite tensor over `ℂ`. -/
abbrev TriQuditTensor (dA dB dC : ℕ) := Fin dA → Fin dB → Fin dC → ℂ

/-- Zero-padded local embedding `TriQuditTensor dA dB dC → TriQuditTensor dA' dB' dC'`
for `dA ≤ dA'`, `dB ≤ dB'`, `dC ≤ dC'`. -/
def embedTriTensor {dA dB dC dA' dB' dC' : ℕ}
    (_hA : dA ≤ dA') (_hB : dB ≤ dB') (_hC : dC ≤ dC')
    (T : TriQuditTensor dA dB dC) : TriQuditTensor dA' dB' dC' :=
  fun a b c =>
    if ha : a.1 < dA then
      if hb : b.1 < dB then
        if hc : c.1 < dC then T ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩ else 0
      else 0
    else 0

theorem embedTriTensor_ne_zero {dA dB dC dA' dB' dC' : ℕ}
    (hA : dA ≤ dA') (hB : dB ≤ dB') (hC : dC ≤ dC')
    {T : TriQuditTensor dA dB dC} (hT : T ≠ 0) :
    embedTriTensor hA hB hC T ≠ 0 := by
  have hex : ∃ a b c, T a b c ≠ 0 := by
    by_contra hall
    apply hT
    funext a b c
    by_contra hne
    exact hall ⟨a, b, c, hne⟩
  rcases hex with ⟨a, b, c, hne⟩
  intro hzero
  have hz := congrFun (congrFun (congrFun hzero ⟨a.1, lt_of_lt_of_le a.2 hA⟩)
    ⟨b.1, lt_of_lt_of_le b.2 hB⟩) ⟨c.1, lt_of_lt_of_le c.2 hC⟩
  simp [embedTriTensor, a.2, b.2, c.2] at hz
  exact hne hz

/-- Single-party tensor power `v^{⊗ m} : Fin (d^m) → ℂ`. -/
def tensorPow1 {d : ℕ} (v : Fin d → ℂ) : (m : ℕ) → (Fin (d ^ m) → ℂ)
  | 0 => fun _ => 1
  | m + 1 => fun x =>
    if hd : 0 < d then
      tensorPow1 v m ⟨x.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr (by rw [← Nat.pow_succ]; exact x.2)⟩ *
        v ⟨x.1 % d, Nat.mod_lt x.1 hd⟩
    else 0

/-- Tripartite tensor power `T^{⊗ m} : TriQuditTensor (dA^m) (dB^m) (dC^m)`. -/
def tensorPow3 {dA dB dC : ℕ} (T : TriQuditTensor dA dB dC) :
    (m : ℕ) → TriQuditTensor (dA ^ m) (dB ^ m) (dC ^ m)
  | 0 => fun _ _ _ => 1
  | m + 1 => fun a b c =>
    if hpos : 0 < dA ∧ 0 < dB ∧ 0 < dC then
      tensorPow3 T m
        ⟨a.1 / dA, (Nat.div_lt_iff_lt_mul hpos.1).mpr (by rw [← Nat.pow_succ]; exact a.2)⟩
        ⟨b.1 / dB, (Nat.div_lt_iff_lt_mul hpos.2.1).mpr (by rw [← Nat.pow_succ]; exact b.2)⟩
        ⟨c.1 / dC, (Nat.div_lt_iff_lt_mul hpos.2.2).mpr (by rw [← Nat.pow_succ]; exact c.2)⟩ *
      T ⟨a.1 % dA, Nat.mod_lt a.1 hpos.1⟩
        ⟨b.1 % dB, Nat.mod_lt b.1 hpos.2.1⟩
        ⟨c.1 % dC, Nat.mod_lt c.1 hpos.2.2⟩
    else 0

private lemma tensor_idx_lt {q r n d : ℕ} (hq : q < d ^ n) (hr : r < d) :
    q * d + r < d ^ (n + 1) := by
  rw [Nat.pow_succ]
  have hle : q + 1 ≤ d ^ n := hq
  calc
    q * d + r < q * d + d := Nat.add_lt_add_left hr (q * d)
    _ = (q + 1) * d := by ring
    _ ≤ d ^ n * d := Nat.mul_le_mul_right d hle

theorem tensorPow3_ne_zero {dA dB dC : ℕ} {T : TriQuditTensor dA dB dC} (hT : T ≠ 0) :
    ∀ m : ℕ, tensorPow3 T m ≠ 0 := by
  have hex : ∃ a₀ b₀ c₀, T a₀ b₀ c₀ ≠ 0 := by
    by_contra hall
    apply hT
    funext a b c
    by_contra hne
    exact hall ⟨a, b, c, hne⟩
  rcases hex with ⟨a₀, b₀, c₀, h0⟩
  have hA : 0 < dA := lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have hB : 0 < dB := lt_of_le_of_lt (Nat.zero_le _) b₀.isLt
  have hC : 0 < dC := lt_of_le_of_lt (Nat.zero_le _) c₀.isLt
  intro m
  induction m with
  | zero =>
    intro hz
    have hv := congrFun (congrFun (congrFun hz ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩
    simp [tensorPow3] at hv
  | succ m ih =>
    have hex_m : ∃ a' b' c', tensorPow3 T m a' b' c' ≠ 0 := by
      by_contra hall
      apply ih
      funext a b c
      by_contra hne
      exact hall ⟨a, b, c, hne⟩
    rcases hex_m with ⟨a', b', c', hm⟩
    let a : Fin (dA ^ (m + 1)) := ⟨a'.1 * dA + a₀.1, tensor_idx_lt a'.isLt a₀.isLt⟩
    let b : Fin (dB ^ (m + 1)) := ⟨b'.1 * dB + b₀.1, tensor_idx_lt b'.isLt b₀.isLt⟩
    let c : Fin (dC ^ (m + 1)) := ⟨c'.1 * dC + c₀.1, tensor_idx_lt c'.isLt c₀.isLt⟩
    intro hz
    have hval := congrFun (congrFun (congrFun hz a) b) c
    have had : (a'.1 * dA + a₀.1) / dA = a'.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt a₀.isLt, zero_add]
    have ham : (a'.1 * dA + a₀.1) % dA = a₀.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a₀.isLt]
    have hbd : (b'.1 * dB + b₀.1) / dB = b'.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt b₀.isLt, zero_add]
    have hbm : (b'.1 * dB + b₀.1) % dB = b₀.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₀.isLt]
    have hcd : (c'.1 * dC + c₀.1) / dC = c'.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt c₀.isLt, zero_add]
    have hcm : (c'.1 * dC + c₀.1) % dC = c₀.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₀.isLt]
    have hsub : tensorPow3 T (m + 1) a b c = tensorPow3 T m a' b' c' * T a₀ b₀ c₀ := by
      simp only [tensorPow3, dif_pos (⟨hA, hB, hC⟩ : 0 < dA ∧ 0 < dB ∧ 0 < dC), a, b, c]
      congr 1
      · congr 1 <;> apply Fin.ext <;> simp [had, hbd, hcd]
      · congr 1 <;> apply Fin.ext <;> simp [ham, hbm, hcm]
    rw [hsub] at hval
    exact mul_ne_zero hm h0 hval

/-- Standard Zariski closure in `TriQuditTensor dA dB dC`: every multivariate complex
polynomial vanishing on `S` vanishes at `T`. -/
def InZariskiClosure {dA dB dC : ℕ} (S : Set (TriQuditTensor dA dB dC))
    (T : TriQuditTensor dA dB dC) : Prop :=
  ∀ P : MvPolynomial (Fin dA × Fin dB × Fin dC) ℂ,
    (∀ U ∈ S, MvPolynomial.eval (fun idx => U idx.1 idx.2.1 idx.2.2) P = 0) →
    MvPolynomial.eval (fun idx => T idx.1 idx.2.1 idx.2.2) P = 0

/-! ## Part 2: `[T3]` Axiomatized OpenAI Euclidean-Price & Star-Extension Interface -/

/-- **`[T3]` Quarantined OpenAI Nov 24, 2026 Euclidean Spectrum Axioms**
(`Thm 1.1`, `Eq. (2.3)`, `Lemma 2.1`, `Thm 3.1(2)`, `Thm 4.3`, `Thm 5.3`) evaluated on the
unit-side equilateral triangle `Δ_3` (where `W(Δ_3) = 3/2`, and spectral point
`F_Euc(T) = 2^{H_Euc(T) / (3/2)}`). -/
structure EuclideanStarAxioms where
  /-- Normalized Euclidean price `H(T; Δ_3)` (in bits) on a unit-side equilateral triangle. -/
  H_Euc : ∀ {dA dB dC : ℕ}, TriQuditTensor dA dB dC → ℝ
  /-- Nonnegativity of `H_Euc`. -/
  H_Euc_nonneg : ∀ {dA dB dC : ℕ} (T : TriQuditTensor dA dB dC), 0 ≤ H_Euc T
  /-- Invariance under nonzero global scalar factors (`Theorem 1.1` / local linear scaling). -/
  H_Euc_smul_eq : ∀ {dA dB dC : ℕ} {c : ℂ} {T : TriQuditTensor dA dB dC},
    c ≠ 0 → T ≠ 0 → H_Euc (c • T) = H_Euc T
  /-- Invariance under local zero-padding embeddings (`Theorem 1.1(2)`). -/
  H_Euc_embed_eq : ∀ {dA dB dC dA' dB' dC' : ℕ}
    (hA : dA ≤ dA') (hB : dB ≤ dB') (hC : dC ≤ dC')
    {T : TriQuditTensor dA dB dC}, T ≠ 0 →
    H_Euc (embedTriTensor hA hB hC T) = H_Euc T
  /-- Additivity of `H_Euc` on tensor powers `T^{⊗ m}` (`m ≥ 1`). -/
  tensorPow3_mul : ∀ {dA dB dC : ℕ} {T : TriQuditTensor dA dB dC}, T ≠ 0 → ∀ m : ℕ,
    H_Euc (tensorPow3 T m) = (m : ℝ) * H_Euc T
  /-- Subadditivity of `F_Euc(T) = 2^{H_Euc(T) / (3/2)}` under ordinary tensor addition
  (from `Theorem 1.1(2)` and `Eq. (2.3)`). -/
  F_Euc_add_le : ∀ {dA dB dC : ℕ} (U V : TriQuditTensor dA dB dC),
    (if U + V = 0 then (0 : ℝ) else (2 : ℝ) ^ (H_Euc (U + V) / (3 / 2 : ℝ))) ≤
      (if U = 0 then (0 : ℝ) else (2 : ℝ) ^ (H_Euc U / (3 / 2 : ℝ))) +
      (if V = 0 then (0 : ℝ) else (2 : ℝ) ^ (H_Euc V / (3 / 2 : ℝ)))
  /-- Zariski closure of price sublevels (`Lemma 2.1` in fixed finite tensor format). -/
  zariski_closure : ∀ {dA dB dC : ℕ} (S : Set (TriQuditTensor dA dB dC))
    (T : TriQuditTensor dA dB dC) (B : ℝ),
    (∀ U ∈ S, U ≠ 0 → H_Euc U ≤ B) → InZariskiClosure S T → T ≠ 0 → H_Euc T ≤ B
  /-- Strict star extension gap `g_Euc(1, 1, 1) > 3/2` (`Theorem 3.1(2)` combined with
  `Corollary 3.4` CAT(0) midpoint uniqueness on Liu–Zhou's 4-party dummy-midpoint flat):
  there exists `ε > 0` such that `g_Euc(1, 1, 1) ≥ 3/2 + ε`. -/
  star_extension_cat0 : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (h : ℕ) (T : TriQuditTensor (2 ^ h) (2 ^ h) (2 ^ h)),
      1 ≤ h ∧ T ≠ 0 ∧ (3 / 2 + ε - δ) * (h : ℝ) < H_Euc T

/-- Spectral point `F_Euc(T) = 2^{H_Euc(T) / (3/2)}` (with `F_Euc(0) = 0`) associated
by `Theorem 1.1(2)` to the unit-side equilateral triangle (`W(Δ_3) = 3/2`). -/
def EuclideanStarAxioms.F_Euc (ax : EuclideanStarAxioms) {dA dB dC : ℕ}
    (T : TriQuditTensor dA dB dC) : ℝ :=
  if T = 0 then 0 else (2 : ℝ) ^ (ax.H_Euc T / (3 / 2 : ℝ))

lemma EuclideanStarAxioms.F_Euc_nonneg (ax : EuclideanStarAxioms) {dA dB dC : ℕ}
    (T : TriQuditTensor dA dB dC) : 0 ≤ ax.F_Euc T := by
  dsimp [EuclideanStarAxioms.F_Euc]
  split_ifs
  · exact le_rfl
  · positivity

lemma EuclideanStarAxioms.F_Euc_smul_le (ax : EuclideanStarAxioms) {dA dB dC : ℕ}
    (c : ℂ) (T : TriQuditTensor dA dB dC) : ax.F_Euc (c • T) ≤ ax.F_Euc T := by
  by_cases hc : c = 0
  · subst hc; simp [EuclideanStarAxioms.F_Euc]; exact ax.F_Euc_nonneg T
  · by_cases hT : T = 0
    · subst hT; simp [EuclideanStarAxioms.F_Euc]
    · have hcT : c • T ≠ 0 := smul_ne_zero hc hT
      simp [EuclideanStarAxioms.F_Euc, hcT, hT, ax.H_Euc_smul_eq hc hT]

lemma EuclideanStarAxioms.F_Euc_sum_le (ax : EuclideanStarAxioms) {dA dB dC R : ℕ}
    (c : Fin R → ℂ) (S : Fin R → TriQuditTensor dA dB dC) :
    ax.F_Euc (∑ i : Fin R, c i • S i) ≤ ∑ i : Fin R, ax.F_Euc (S i) := by
  have hgen : ∀ (s : Finset (Fin R)),
      ax.F_Euc (∑ i ∈ s, c i • S i) ≤ ∑ i ∈ s, ax.F_Euc (c i • S i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [EuclideanStarAxioms.F_Euc]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd := ax.F_Euc_add_le (c a • S a) (∑ i ∈ s, c i • S i)
      change ax.F_Euc (c a • S a + ∑ i ∈ s, c i • S i) ≤
        ax.F_Euc (c a • S a) + ax.F_Euc (∑ i ∈ s, c i • S i) at hadd
      exact hadd.trans (add_le_add le_rfl ih)
  calc
    ax.F_Euc (∑ i : Fin R, c i • S i) ≤ ∑ i : Fin R, ax.F_Euc (c i • S i) := hgen Finset.univ
    _ ≤ ∑ i : Fin R, ax.F_Euc (S i) :=
      Finset.sum_le_sum fun i _ => ax.F_Euc_smul_le (c i) (S i)

lemma EuclideanStarAxioms.F_Euc_tensorPow3 (ax : EuclideanStarAxioms) {dA dB dC : ℕ}
    {T : TriQuditTensor dA dB dC} (hT : T ≠ 0) (m : ℕ) :
    ax.F_Euc (tensorPow3 T m) = (ax.F_Euc T) ^ m := by
  have hTm : tensorPow3 T m ≠ 0 := tensorPow3_ne_zero hT m
  simp only [EuclideanStarAxioms.F_Euc, if_neg hT, if_neg hTm, ax.tensorPow3_mul hT m]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (ax.H_Euc T / (3 / 2 : ℝ))) m,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

lemma EuclideanStarAxioms.F_Euc_embed_eq (ax : EuclideanStarAxioms)
    {dA dB dC dA' dB' dC' : ℕ} (hA : dA ≤ dA') (hB : dB ≤ dB') (hC : dC ≤ dC')
    (T : TriQuditTensor dA dB dC) :
    ax.F_Euc (embedTriTensor hA hB hC T) = ax.F_Euc T := by
  by_cases hT : T = 0
  · subst hT
    have hz : embedTriTensor hA hB hC (0 : TriQuditTensor dA dB dC) = 0 := by
      ext a b c; simp [embedTriTensor]
    rw [hz]
    simp [EuclideanStarAxioms.F_Euc]
  · have hTe : embedTriTensor hA hB hC T ≠ 0 := embedTriTensor_ne_zero hA hB hC hT
    simp only [EuclideanStarAxioms.F_Euc, if_neg hTe, if_neg hT, ax.H_Euc_embed_eq hA hB hC hT]

/-- **`[T3]` Prime-Qudit Stabilizer BFG-to-Price Platform**:
connects any prime-qudit stabilizer predicate `IsStab` via local Clifford BFG normal form
to our `[T1]` Lagrangian `L` (`tripartite_bfg_std_zmod`) and encapsulates postselected
Clifford gadgets (`CliffordGadget`). -/
structure QuditBFGPlatform (p : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop) where
  /-- Canonical tripartite grouping `Fin (nA + nB + nC)` qudits → `TriQuditTensor`. -/
  groupTri : ∀ (nA nB nC : ℕ),
    ((Fin (nA + nB + nC) → ZMod p) → ℂ) →ₗ[ℂ] TriQuditTensor (p ^ nA) (p ^ nB) (p ^ nC)
  /-- BFG local Clifford equivalence: every stabilizer state corresponds to a Lagrangian `L`
  whose wires `m_XY` and triples `g` bound `H_Euc` (`Theorem 1.1(1)` & `Theorem 5.3`). -/
  bfg_price_via_lagrange : ∀ (nA nB nC : ℕ) (σ : (Fin (nA + nB + nC) → ZMod p) → ℂ),
    IsStab (nA + nB + nC) σ →
    ∃ L : Submodule (ZMod p) (TriSpace (StdPhaseSpace (ZMod p) nA)
        (StdPhaseSpace (ZMod p) nB) (StdPhaseSpace (ZMod p) nC)),
      (L ≤ (triOmega (stdSympForm (ZMod p) nA) (stdSympForm (ZMod p) nB)
        (stdSympForm (ZMod p) nC)).orthogonal L) ∧
      (Module.finrank (ZMod p) L = nA + nB + nC) ∧
      ax.H_Euc (groupTri nA nB nC σ) ≤
        ((mAB (stdSympForm (ZMod p) nA) L : ℝ) +
         (mBC (stdSympForm (ZMod p) nB) L : ℝ) +
         (mCA (stdSympForm (ZMod p) nC) L : ℝ) +
         (3 / 2 : ℝ) * (ghzCount L : ℝ)) * (Real.log p / Real.log 2)

/-- A fixed postselected Clifford gadget family `(c₀, h₀)` acting on `M * c₀ * k` qudits
preserving stabilizer decompositions (computational-basis projection + Clifford unitaries). -/
structure PostselectedCliffordGadget (p k : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop)
    (plat : QuditBFGPlatform p ax IsStab) (h₀ c₀ : ℕ)
    (ψ : (Fin k → ZMod p) → ℂ) where
  baseOp : ((Fin (c₀ * k) → ZMod p) → ℂ) →ₗ[ℂ] TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀)
  powOp : ∀ M : ℕ, ((Fin (M * c₀ * k) → ZMod p) → ℂ) →ₗ[ℂ]
    TriQuditTensor (p ^ (M * h₀)) (p ^ (M * h₀)) (p ^ (M * h₀))
  powOp_magic : ∀ M : ℕ,
    powOp M (quditTensorPow ψ (M * c₀)) =
      embedTriTensor (by rw [← pow_mul, mul_comm] : (p ^ h₀) ^ M ≤ p ^ (M * h₀))
        (by rw [← pow_mul, mul_comm] : (p ^ h₀) ^ M ≤ p ^ (M * h₀))
        (by rw [← pow_mul, mul_comm] : (p ^ h₀) ^ M ≤ p ^ (M * h₀))
        (tensorPow3 (baseOp (quditTensorPow ψ c₀)) M)
  powOp_stab : ∀ (M : ℕ) (σ : (Fin (M * c₀ * k) → ZMod p) → ℂ),
    IsStab (M * c₀ * k) σ →
    powOp M σ = 0 ∨
    ∃ (α : ℂ) (τ : (Fin (M * h₀ + M * h₀ + M * h₀) → ZMod p) → ℂ),
      IsStab (M * h₀ + M * h₀ + M * h₀) τ ∧
      powOp M σ = α • plat.groupTri (M * h₀) (M * h₀) (M * h₀) τ

/-- Algebraic Zariski-density condition (Campbell–Anwar–Browne / Sawicki–Karnas + explicit
postselected Clifford gadget witnesses) at balanced target qudit block `(h₀, h₀, h₀)`.
Quantifies existentially over finite copy counts `1 ≤ c` inside the gadget set so the image
union can be genuinely Zariski-dense in `TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀)`. -/
def ZariskiDenseCliffordGadgets (p k : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop)
    (plat : QuditBFGPlatform p ax IsStab) (h₀ : ℕ)
    (ψ : (Fin k → ZMod p) → ℂ) : Prop :=
  ∀ T : TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀),
    InZariskiClosure
      { U : TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀) |
        ∃ (c : ℕ) (G : PostselectedCliffordGadget p k ax IsStab plat h₀ c ψ),
          1 ≤ c ∧ U = G.baseOp (quditTensorPow ψ c) } T

/-! ## Part 3: Core Combined Theorems (`[T1]` + `[T3]`) -/

/-- **`[T1] + [T3]` BFG Stabilizer Price Ceiling**:
Combining `[T1]` `tripartite_bfg_std_zmod` with `QuditBFGPlatform.bfg_price_via_lagrange` gives
`H_Euc(σ) ≤ ((nA + nB + nC) / 2) * log₂(p)`, and `F_Euc(σ) ≤ p^h` on balanced `(h, h, h)` qudits. -/
theorem bfg_price_ceiling (p : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    {IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop}
    (plat : QuditBFGPlatform p ax IsStab)
    (nA nB nC : ℕ) (σ : (Fin (nA + nB + nC) → ZMod p) → ℂ)
    (hσ : IsStab (nA + nB + nC) σ) :
    ax.H_Euc (plat.groupTri nA nB nC σ) ≤
      (((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2) * (Real.log p / Real.log 2) := by
  obtain ⟨L, hIso, hLag, hH⟩ := plat.bfg_price_via_lagrange nA nB nC σ hσ
  have ⟨hbfg1, hbfg2⟩ := tripartite_bfg_std_zmod p nA nB nC L hIso hLag
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 ≤ Real.log p := (Real.log_pos hp_gt1).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac : 0 ≤ Real.log p / Real.log 2 := div_nonneg hlogp hlog2.le
  have hsum_le : (mAB (stdSympForm (ZMod p) nA) L : ℝ) +
      (mBC (stdSympForm (ZMod p) nB) L : ℝ) +
      (mCA (stdSympForm (ZMod p) nC) L : ℝ) +
      (3 / 2 : ℝ) * (ghzCount L : ℝ) ≤
      ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 := by linarith
  exact hH.trans (mul_le_mul_of_nonneg_right hsum_le hfac)

theorem bfg_F_Euc_balanced_ceiling (p : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    {IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop}
    (plat : QuditBFGPlatform p ax IsStab)
    (h : ℕ) (σ : (Fin (h + h + h) → ZMod p) → ℂ)
    (hσ : IsStab (h + h + h) σ) :
    ax.F_Euc (plat.groupTri h h h σ) ≤ (p : ℝ) ^ h := by
  dsimp [EuclideanStarAxioms.F_Euc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  split_ifs
  · positivity
  · have hH := bfg_price_ceiling p ax plat h h h σ hσ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ax.H_Euc (plat.groupTri h h h σ) / (3 / 2 : ℝ) ≤
        (h : ℝ) * (Real.log p / Real.log 2) := by linarith
    have hexp : Real.log 2 * (ax.H_Euc (plat.groupTri h h h σ) / (3 / 2 : ℝ)) ≤
        (h : ℝ) * Real.log p := by
      have hm := mul_le_mul_of_nonneg_left hdiv hlog2.le
      have hcan : Real.log 2 * ((h : ℝ) * (Real.log p / Real.log 2)) = (h : ℝ) * Real.log p := by
        field_simp [hlog2.ne']
      linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      Real.exp (Real.log 2 * (ax.H_Euc (plat.groupTri h h h σ) / (3 / 2 : ℝ)))
          ≤ Real.exp ((h : ℝ) * Real.log p) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (Real.log p * (h : ℝ)) := by ring_nf
      _ = (p : ℝ) ^ (h : ℝ) := (Real.rpow_def_of_pos hp_pos _).symm
      _ = (p : ℝ) ^ h := Real.rpow_natCast (p : ℝ) h

/-- **`[T1] + [T3]` Star-Extension Separation Theorem (`g_Euc > 3/2` in Prime Dimension `p`)**:
For every prime `p`, using the `[T3]` strict gap `3/2 + ε` (`ε > 0`) and choosing `K ≥ 1` with
`3 / (2 * K) < ε / 2`, the elementary natural-number embedding `2^{m h_1} ≤ p^{h_0}` with
`p^{K h_0} < 2^{(K+1) m h_1}` (`m = K * p`) constructs an explicit `h_0 ≥ 1` and nonzero tensor
`T_*` on `(p^{h_0}, p^{h_0}, p^{h_0})` strictly exceeding the stabilizer ceiling `(3/2) h_0 log₂(p)`. -/
theorem star_gap_exceeds_stabilizer_ceiling (p : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms) :
    ∃ (h₀ : ℕ) (Tstar : TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀)),
      1 ≤ h₀ ∧ Tstar ≠ 0 ∧
      ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2) < ax.H_Euc Tstar := by
  obtain ⟨ε, hε_pos, hstar⟩ := ax.star_extension_cat0
  let ε' : ℝ := ε / 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨h₁, T₁, hh₁, hT₁, hH₁⟩ := hstar ε' hε'_pos
  have hH₁' : (3 / 2 + ε') * (h₁ : ℝ) < ax.H_Euc T₁ := by
    have hsub : 3 / 2 + ε - ε' = 3 / 2 + ε' := by dsimp [ε']; ring
    rwa [hsub] at hH₁
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hε'_pos)
  let K : ℕ := K₀ + 1
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_rate : (3 / 2 : ℝ) * (((K : ℝ) + 1) / (K : ℝ)) < 3 / 2 + ε' := by
    have h1div : (1 : ℝ) / (K : ℝ) < (2 / 3 : ℝ) * ε' := by
      simpa [K, Nat.cast_add, Nat.cast_one] using hK₀
    have hmul32 : (3 / 2 : ℝ) * ((1 : ℝ) / (K : ℝ)) < (3 / 2 : ℝ) * ((2 / 3 : ℝ) * ε') :=
      mul_lt_mul_of_pos_left h1div (by norm_num)
    have hsplit : (3 / 2 : ℝ) * (((K : ℝ) + 1) / (K : ℝ)) =
        3 / 2 + (3 / 2 : ℝ) * ((1 : ℝ) / (K : ℝ)) := by
      field_simp [hK_posR.ne']
    calc
      (3 / 2 : ℝ) * (((K : ℝ) + 1) / (K : ℝ))
          = 3 / 2 + (3 / 2 : ℝ) * ((1 : ℝ) / (K : ℝ)) := hsplit
      _ < 3 / 2 + (3 / 2 : ℝ) * ((2 / 3 : ℝ) * ε') := (add_lt_add_iff_left (3 / 2 : ℝ)).2 hmul32
      _ = 3 / 2 + ε' := by ring
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let m : ℕ := K * p
  have hm_pos : 1 ≤ m := Nat.mul_pos hK_pos (lt_trans Nat.zero_lt_one hp_gt1)
  have hex_h0 : ∃ h : ℕ, 2 ^ (m * h₁) ≤ p ^ h := ⟨m * h₁, Nat.pow_le_pow_left hp_gt1 (m * h₁)⟩
  classical
  let h₀ : ℕ := Nat.find hex_h0
  have hh0_le : 2 ^ (m * h₁) ≤ p ^ h₀ := Nat.find_spec hex_h0
  have hh0_pos : 1 ≤ h₀ := by
    by_contra hzero
    have h0 : h₀ = 0 := by omega
    rw [h0, pow_zero] at hh0_le
    have h2ge2 : 2 ≤ 2 ^ (m * h₁) := by
      have : 1 ≤ m * h₁ := Nat.mul_pos hm_pos hh₁
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m * h₁) := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hh0_pred : p ^ (h₀ - 1) < 2 ^ (m * h₁) :=
    Nat.lt_of_not_ge (Nat.find_min hex_h0 (by omega))
  have hpK : p ^ K < 2 ^ (m * h₁) := by
    have hp2 : p < 2 ^ p := Nat.lt_two_pow_self
    calc
      p ^ K < (2 ^ p) ^ K := Nat.pow_lt_pow_left hp2 (by omega)
      _ = 2 ^ (K * p) := by rw [← pow_mul, mul_comm p K]
      _ ≤ 2 ^ (m * h₁) := by
        apply Nat.pow_le_pow_right (by norm_num)
        dsimp [m]
        exact Nat.le_mul_of_pos_right (K * p) hh₁
  have hpow_strict : p ^ (K * h₀) < 2 ^ ((K + 1) * (m * h₁)) := by
    have hdec : K * h₀ = K + K * (h₀ - 1) := by
      calc
        K * h₀ = K * (1 + (h₀ - 1)) := by congr 1; omega
        _ = K + K * (h₀ - 1) := by ring
    rw [hdec, pow_add]
    have hK_lt : (p ^ (h₀ - 1)) ^ K < (2 ^ (m * h₁)) ^ K :=
      Nat.pow_lt_pow_left hh0_pred (by omega)
    rw [← pow_mul, mul_comm (h₀ - 1) K] at hK_lt
    have hmid1 : p ^ K * p ^ (K * (h₀ - 1)) < 2 ^ (m * h₁) * p ^ (K * (h₀ - 1)) :=
      Nat.mul_lt_mul_of_pos_right hpK (by positivity)
    have hmid2 : 2 ^ (m * h₁) * p ^ (K * (h₀ - 1)) ≤ 2 ^ (m * h₁) * (2 ^ (m * h₁)) ^ K :=
      Nat.mul_le_mul_left _ hK_lt.le
    calc
      p ^ K * p ^ (K * (h₀ - 1)) < 2 ^ (m * h₁) * (2 ^ (m * h₁)) ^ K :=
        lt_of_lt_of_le hmid1 hmid2
      _ = 2 ^ (m * h₁) * 2 ^ (m * h₁ * K) := by rw [← pow_mul]
      _ = 2 ^ ((K + 1) * (m * h₁)) := by rw [← pow_add]; congr 1; ring
  have hdim_le : (2 ^ h₁) ^ m ≤ p ^ h₀ := by rwa [← pow_mul, mul_comm h₁ m]
  let Tstar : TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀) :=
    embedTriTensor hdim_le hdim_le hdim_le (tensorPow3 T₁ m)
  refine ⟨h₀, Tstar, hh0_pos, embedTriTensor_ne_zero _ _ _ (tensorPow3_ne_zero hT₁ m), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hreal_lt : ((p : ℝ) ^ (K * h₀)) < ((2 : ℝ) ^ ((K + 1) * (m * h₁))) := by
    exact_mod_cast hpow_strict
  have hlog_lt := Real.log_lt_log (by positivity) hreal_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have hdiv_K : (h₀ : ℝ) * (Real.log p / Real.log 2) <
      (((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ)) := by
    have hk2_pos : 0 < (K : ℝ) * Real.log 2 := mul_pos hK_posR hlog2
    have hlt_inv := mul_lt_mul_of_pos_right hlog_lt (inv_pos.mpr hk2_pos)
    have hL : (K : ℝ) * (h₀ : ℝ) * Real.log p * ((K : ℝ) * Real.log 2)⁻¹ =
        (h₀ : ℝ) * (Real.log p / Real.log 2) := by
      field_simp [hK_posR.ne', hlog2.ne']
    have hR : ((K : ℝ) + 1) * ((m : ℝ) * (h₁ : ℝ)) * Real.log 2 * ((K : ℝ) * Real.log 2)⁻¹ =
        (((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ)) := by
      field_simp [hK_posR.ne', hlog2.ne']
    calc
      (h₀ : ℝ) * (Real.log p / Real.log 2)
          = (K : ℝ) * (h₀ : ℝ) * Real.log p * ((K : ℝ) * Real.log 2)⁻¹ := hL.symm
      _ < ((K : ℝ) + 1) * ((m : ℝ) * (h₁ : ℝ)) * Real.log 2 * ((K : ℝ) * Real.log 2)⁻¹ := hlt_inv
      _ = (((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ)) := hR
  have hrate : ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2) <
      (m : ℝ) * ((3 / 2 + ε') * (h₁ : ℝ)) := by
    have h1 : ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2) <
        (3 / 2 : ℝ) * ((((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ))) := by
      calc
        ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2)
            = (3 / 2 : ℝ) * ((h₀ : ℝ) * (Real.log p / Real.log 2)) := by ring
        _ < (3 / 2 : ℝ) * ((((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ))) :=
          mul_lt_mul_of_pos_left hdiv_K (by norm_num : (0 : ℝ) < 3 / 2)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hh1_nonneg : (0 : ℝ) ≤ (h₁ : ℝ) := by positivity
    have h2 : (3 / 2 : ℝ) * ((((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ))) ≤
        (m : ℝ) * ((3 / 2 + ε') * (h₁ : ℝ)) := by
      calc
        (3 / 2 : ℝ) * ((((K : ℝ) + 1) / (K : ℝ)) * ((m : ℝ) * (h₁ : ℝ)))
            = ((3 / 2 : ℝ) * (((K : ℝ) + 1) / (K : ℝ))) * ((m : ℝ) * (h₁ : ℝ)) := by ring
        _ ≤ (3 / 2 + ε') * ((m : ℝ) * (h₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_rate.le (mul_nonneg hm_nonneg hh1_nonneg)
        _ = (m : ℝ) * ((3 / 2 + ε') * (h₁ : ℝ)) := by ring
    exact lt_of_lt_of_le h1 h2
  have hT_eq : ax.H_Euc Tstar = (m : ℝ) * ax.H_Euc T₁ := by
    dsimp [Tstar]
    rw [ax.H_Euc_embed_eq hdim_le hdim_le hdim_le (tensorPow3_ne_zero hT₁ m),
      ax.tensorPow3_mul hT₁ m]
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmul : (m : ℝ) * ((3 / 2 + ε') * (h₁ : ℝ)) < (m : ℝ) * ax.H_Euc T₁ :=
    mul_lt_mul_of_pos_left hH₁' hm_posR
  calc
    ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2)
        < (m : ℝ) * ((3 / 2 + ε') * (h₁ : ℝ)) := hrate
    _ < (m : ℝ) * ax.H_Euc T₁ := hmul
    _ = ax.H_Euc Tstar := hT_eq.symm

/-- **`[T1] + [T3]` General Prime-Qudit Exponential Lower Bound for Exact Stabilizer Rank**:
For any prime `p` (`Fact p.Prime`) and magic state `ψ` generating Zariski-dense postselected
Clifford gadgets on the star-extension width `(h₀, h₀, h₀)`, exact stabilizer rank satisfies
`χ(|ψ⟩^{⊗ n}) ≥ p^{c n}` for an explicit constant `c > 0` and all `n ≥ c₀`. -/
theorem exact_stab_rank_exp_lower_bound (p k : ℕ) [Fact p.Prime] (ax : EuclideanStarAxioms)
    (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop)
    (plat : QuditBFGPlatform p ax IsStab)
    (ψ : (Fin k → ZMod p) → ℂ)
    (hproj : ∀ (n m R : ℕ), m ≤ n →
      HasExactStabDecomp IsStab (n * k) (quditTensorPow ψ n) R →
      HasExactStabDecomp IsStab (m * k) (quditTensorPow ψ m) R)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets p k ax IsStab plat h₀ ψ) :
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (n R : ℕ), n₀ ≤ n →
        HasExactStabDecomp IsStab (n * k) (quditTensorPow ψ n) R →
        (p : ℝ) ^ (c * (n : ℝ)) ≤ (R : ℝ) := by
  obtain ⟨h₀, Tstar, hh₀_ge1, hTstar_ne0, hTstar_gt⟩ := star_gap_exceeds_stabilizer_ceiling p ax
  have hdense := hzar h₀ hh₀_ge1
  let B : ℝ := ((3 / 2 : ℝ) * (h₀ : ℝ)) * (Real.log p / Real.log 2)
  let Aset : Set (TriQuditTensor (p ^ h₀) (p ^ h₀) (p ^ h₀)) :=
    { U | ∃ (c : ℕ) (G : PostselectedCliffordGadget p k ax IsStab plat h₀ c ψ),
            1 ≤ c ∧ U = G.baseOp (quditTensorPow ψ c) }
  have hex_gadget : ∃ (c₀ : ℕ) (G₀ : PostselectedCliffordGadget p k ax IsStab plat h₀ c₀ ψ),
      1 ≤ c₀ ∧ G₀.baseOp (quditTensorPow ψ c₀) ≠ 0 ∧
      B < ax.H_Euc (G₀.baseOp (quditTensorPow ψ c₀)) := by
    by_contra hnone
    have hall_le : ∀ U ∈ Aset, U ≠ 0 → ax.H_Euc U ≤ B := by
      rintro U ⟨c, G, hc, rfl⟩ hUne
      by_contra hgt
      apply hnone
      exact ⟨c, G, hc, hUne, lt_of_not_ge hgt⟩
    have hTstar_le := ax.zariski_closure Aset Tstar B hall_le (hdense Tstar) hTstar_ne0
    exact (lt_irrefl B) (lt_of_lt_of_le hTstar_gt hTstar_le)
  rcases hex_gadget with ⟨c₀, G₀, hc₀_ge1, hT₀_ne, hT₀_gt⟩
  let T₀ := G₀.baseOp (quditTensorPow ψ c₀)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF₀_gt : (p : ℝ) ^ h₀ < ax.F_Euc T₀ := by
    dsimp [EuclideanStarAxioms.F_Euc]
    rw [if_neg hT₀_ne, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdiv : (h₀ : ℝ) * (Real.log p / Real.log 2) < ax.H_Euc T₀ / (3 / 2 : ℝ) := by
      dsimp [B] at hT₀_gt
      linarith
    have hexp : (h₀ : ℝ) * Real.log p < Real.log 2 * (ax.H_Euc T₀ / (3 / 2 : ℝ)) := by
      have hm := mul_lt_mul_of_pos_left hdiv hlog2_pos
      have hcan : Real.log 2 * ((h₀ : ℝ) * (Real.log p / Real.log 2)) = (h₀ : ℝ) * Real.log p := by
        field_simp [hlog2_pos.ne']
      linarith
    have hpow_eq : (p : ℝ) ^ h₀ = Real.exp ((h₀ : ℝ) * Real.log p) := by
      rw [← Real.rpow_natCast (p : ℝ) h₀, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hpow_eq]
    exact Real.exp_lt_exp.mpr hexp
  let α : ℝ := ax.F_Euc T₀ / (p : ℝ) ^ h₀
  have hph0_pos : (0 : ℝ) < (p : ℝ) ^ h₀ := by positivity
  have hα_gt1 : 1 < α := (one_lt_div hph0_pos).2 hF₀_gt
  let c : ℝ := (Real.log α / Real.log p) / (2 * (c₀ : ℝ))
  have hc_pos : 0 < c := by
    have ha : 0 < Real.log α := Real.log_pos hα_gt1
    have hc0R : (0 : ℝ) < (2 * (c₀ : ℝ)) := by exact_mod_cast (by omega : 0 < 2 * c₀)
    exact div_pos (div_pos ha hlogp_pos) hc0R
  refine ⟨c₀, c, hc₀_ge1, hc_pos, ?_⟩
  intro n R hn hdecomp
  let M : ℕ := n / c₀
  have hM_pos : 1 ≤ M := Nat.div_pos hn hc₀_ge1
  have hdivmod : M * c₀ + n % c₀ = n := by rw [mul_comm]; exact Nat.div_add_mod n c₀
  have hM_le : M * c₀ ≤ n := by omega
  have hdecompM : HasExactStabDecomp IsStab (M * c₀ * k) (quditTensorPow ψ (M * c₀)) R :=
    hproj n (M * c₀) R hM_le hdecomp
  rcases hdecompM with ⟨coeff, σ, hσ, hsum⟩
  let S : Fin R → TriQuditTensor (p ^ (M * h₀)) (p ^ (M * h₀)) (p ^ (M * h₀)) :=
    fun r => G₀.powOp M (σ r)
  have hS_bound : ∀ r : Fin R, ax.F_Euc (S r) ≤ (p : ℝ) ^ (M * h₀) := by
    intro r
    rcases G₀.powOp_stab M (σ r) (hσ r) with hzero | ⟨β, τ, hτ, heq⟩
    · dsimp [S]; rw [hzero]; simp [EuclideanStarAxioms.F_Euc]
    · dsimp [S]; rw [heq]
      exact (ax.F_Euc_smul_le β _).trans (bfg_F_Euc_balanced_ceiling p ax plat (M * h₀) τ hτ)
  have hdim : (p ^ h₀) ^ M ≤ p ^ (M * h₀) := by rw [← pow_mul, mul_comm]
  let TstarM : TriQuditTensor (p ^ (M * h₀)) (p ^ (M * h₀)) (p ^ (M * h₀)) :=
    embedTriTensor hdim hdim hdim (tensorPow3 T₀ M)
  have hlin : TstarM = ∑ r : Fin R, coeff r • S r := by
    calc
      TstarM = G₀.powOp M (quditTensorPow ψ (M * c₀)) := (G₀.powOp_magic M).symm
      _ = G₀.powOp M (∑ r : Fin R, coeff r • σ r) := by rw [hsum]
      _ = ∑ r : Fin R, coeff r • G₀.powOp M (σ r) := by simp only [map_sum, map_smul]
  have hFE : ax.F_Euc TstarM ≤ (R : ℝ) * (p : ℝ) ^ (M * h₀) := by
    rw [hlin]
    calc
      ax.F_Euc (∑ r : Fin R, coeff r • S r) ≤ ∑ r : Fin R, ax.F_Euc (S r) :=
        ax.F_Euc_sum_le coeff S
      _ ≤ ∑ _r : Fin R, (p : ℝ) ^ (M * h₀) := Finset.sum_le_sum fun r _ => hS_bound r
      _ = (R : ℝ) * (p : ℝ) ^ (M * h₀) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hFM : ax.F_Euc T₀ ^ M ≤ (R : ℝ) * ((p : ℝ) ^ h₀) ^ M := by
    have hF_eq : ax.F_Euc TstarM = ax.F_Euc T₀ ^ M := by
      dsimp [TstarM]
      rw [ax.F_Euc_embed_eq hdim hdim hdim (tensorPow3 T₀ M), ax.F_Euc_tensorPow3 hT₀_ne M]
    rw [← hF_eq, ← pow_mul, mul_comm h₀ M]
    exact hFE
  have halphaM : α ^ M ≤ (R : ℝ) := by
    dsimp [α]
    rw [div_pow]
    have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ h₀) ^ M := by positivity
    exact (div_le_iff₀ hpow_pos).2 hFM
  have hn_lt : n < (M + 1) * c₀ := by
    have hrem : n % c₀ < c₀ := Nat.mod_lt n hc₀_ge1
    calc
      n = M * c₀ + n % c₀ := hdivmod.symm
      _ < M * c₀ + c₀ := Nat.add_lt_add_left hrem (M * c₀)
      _ = (M + 1) * c₀ := by ring
  have hn_le2M : (n : ℝ) ≤ 2 * (c₀ : ℝ) * (M : ℝ) := by
    have hm1 : M + 1 ≤ 2 * M := by omega
    have hnat : n ≤ 2 * M * c₀ := hn_lt.le.trans (Nat.mul_le_mul_right c₀ hm1)
    have hreal : (n : ℝ) ≤ (2 * M * c₀ : ℕ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (pow_pos (by linarith : 0 < α) M) halphaM
  have hexp_cmp : Real.log p * (c * (n : ℝ)) ≤ (M : ℝ) * Real.log α := by
    have ha : 0 < Real.log α := Real.log_pos hα_gt1
    have hc_def : c * (2 * (c₀ : ℝ)) = Real.log α / Real.log p := by
      dsimp [c]
      have hc0_ne : (2 * (c₀ : ℝ)) ≠ 0 := by exact_mod_cast (by omega : 2 * c₀ ≠ 0)
      exact div_mul_cancel₀ _ hc0_ne
    calc
      Real.log p * (c * (n : ℝ)) ≤ Real.log p * (c * (2 * (c₀ : ℝ) * (M : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hlogp_pos.le
        exact mul_le_mul_of_nonneg_left hn_le2M hc_pos.le
      _ = (Real.log p * (c * (2 * (c₀ : ℝ)))) * (M : ℝ) := by ring
      _ = (Real.log p * (Real.log α / Real.log p)) * (M : ℝ) := by rw [hc_def]
      _ = (M : ℝ) * Real.log α := by
        rw [mul_div_cancel₀ _ hlogp_pos.ne']; ring
  have hpow_le : (p : ℝ) ^ (c * (n : ℝ)) ≤ α ^ M := by
    rw [Real.rpow_def_of_pos hp_pos, ← Real.rpow_natCast α M,
      Real.rpow_def_of_pos (by linarith : 0 < α), mul_comm (Real.log α) (M : ℝ)]
    exact Real.exp_le_exp.mpr hexp_cmp
  exact hpow_le.trans halphaM

/-! ## Part 4: Instantiations for `|W_3⟩` and All Four Qutrit Magic Orbits -/

/-- **`[T1] + [T3]` Exponential Exact Stabilizer Rank Lower Bound for `|W_3⟩`**:
Combines `[T1]` `w3_exact_stab_rank_le_two` (`χ(|W_3⟩) ≤ 2`), `[T1]` `w3_non_root_of_unity`
(`∀ n ≠ 0, ((3+4i)/5)^n ≠ 1`), and `exact_stab_rank_exp_lower_bound` (`p = 2, k = 3`) under
the Zariski-density hypothesis of postselected Clifford+`|W_3⟩` gadgets (supported algebraically
by the non-unitary injection `⟨+|_1 ⟨+|_2 |W_3⟩ ∝ 2|0⟩+|1⟩` and infinite-order phase gate). -/
theorem w3_exact_stab_rank_exp_lower_bound (ax : EuclideanStarAxioms)
    (plat : QuditBFGPlatform 2 ax IsQubitStabilizer)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets 2 3 ax IsQubitStabilizer plat h₀ W3State) :
    StabilizerDecompQubit 3 W3State 2 ∧
    (∀ n : ℕ, n ≠ 0 → (((3 + 4 * Complex.I) / 5 : ℂ) ^ n) ≠ 1) ∧
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (n R : ℕ), n₀ ≤ n →
        StabilizerDecompQubit (n * 3) (quditTensorPow W3State n) R →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (R : ℝ) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨n₀, c, hn₀, hc, hbd⟩ :=
    exact_stab_rank_exp_lower_bound 2 3 ax IsQubitStabilizer plat W3State
      (quditTensorPow_proj_decomp isQubitStabilizer_proj_suffix ⟨![0, 0, 1], w3_nonzero_entry⟩)
      hzar
  refine ⟨w3_exact_stab_rank_le_two, w3_non_root_of_unity, n₀, c, hn₀, hc, ?_⟩
  intro n R hn hdec
  exact hbd n R hn hdec

/-- **`[T1] + [T3]` Strange Qutrit State `|S_3⟩` Exponential Exact Stabilizer Rank Bound**:
Bundles `[T1]` `s3_not_stabilizer`, `[T1]` `s3_sq_exact_stab_rank_le_two` (crediting Labib–Russo
`arXiv:2605.28586`), `[T1]` `s3_extent_strict_non_multiplicative` (`3 < 4`), and the `3^{Ω(m)}`
exact stabilizer rank lower bound under Zariski density (escaped cleanly via two copies
`(F_3 ⊗ ⟨0|) SUM_{1→2} |S_3⟩^{⊗ 2} = -(1/√2) X^2 |N_3⟩`, bypassing the single-copy `F_3 |S_3⟩ = i|S_3⟩` trap). -/
theorem s3_exact_stab_rank_exp_lower_bound (ax : EuclideanStarAxioms)
    (plat : QuditBFGPlatform 3 ax IsQutritStabilizer)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets 3 1 ax IsQutritStabilizer plat h₀ S3State) :
    ¬ IsQutritStabilizer 1 S3State ∧
    StabilizerDecompQutrit 2 S3SqState 2 ∧
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (m R : ℕ), n₀ ≤ m →
        StabilizerDecompQutrit (m * 1) (quditTensorPow S3State m) R →
        (3 : ℝ) ^ (c * (m : ℝ)) ≤ (R : ℝ) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n₀, c, hn₀, hc, hbd⟩ :=
    exact_stab_rank_exp_lower_bound 3 1 ax IsQutritStabilizer plat S3State
      (quditTensorPow_proj_decomp isQutritStabilizer_proj_suffix ⟨![1], s3_nonzero_entry⟩)
      hzar
  refine ⟨s3_not_stabilizer.2, s3_sq_exact_stab_rank_le_two, n₀, c, hn₀, hc, ?_⟩
  intro m R hm hdec
  exact hbd m R hm hdec

/-- **`[T1] + [T3]` Norrell State `|N_3⟩` Exponential Exact Stabilizer Rank Lower Bound (`3^{Ω(m)}`)**. -/
theorem n3_exact_stab_rank_exp_lower_bound (ax : EuclideanStarAxioms)
    (plat : QuditBFGPlatform 3 ax IsQutritStabilizer)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets 3 1 ax IsQutritStabilizer plat h₀ N3State) :
    ¬ IsQutritStabilizer 1 N3State ∧
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (m R : ℕ), n₀ ≤ m →
        StabilizerDecompQutrit (m * 1) (quditTensorPow N3State m) R →
        (3 : ℝ) ^ (c * (m : ℝ)) ≤ (R : ℝ) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n₀, c, hn₀, hc, hbd⟩ :=
    exact_stab_rank_exp_lower_bound 3 1 ax IsQutritStabilizer plat N3State
      (quditTensorPow_proj_decomp isQutritStabilizer_proj_suffix ⟨![0], n3_nonzero_entry⟩)
      hzar
  refine ⟨n3_not_stabilizer.2, n₀, c, hn₀, hc, ?_⟩
  intro m R hm hdec
  exact hbd m R hm hdec

/-- **`[T1] + [T3]` Hadamard Eigenstate `|H_3⟩` Exponential Exact Stabilizer Rank Lower Bound (`3^{Ω(m)}`)**. -/
theorem h3_exact_stab_rank_exp_lower_bound (ax : EuclideanStarAxioms)
    (plat : QuditBFGPlatform 3 ax IsQutritStabilizer)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets 3 1 ax IsQutritStabilizer plat h₀ H3State) :
    ¬ IsQutritStabilizer 1 H3State ∧
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (m R : ℕ), n₀ ≤ m →
        StabilizerDecompQutrit (m * 1) (quditTensorPow H3State m) R →
        (3 : ℝ) ^ (c * (m : ℝ)) ≤ (R : ℝ) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n₀, c, hn₀, hc, hbd⟩ :=
    exact_stab_rank_exp_lower_bound 3 1 ax IsQutritStabilizer plat H3State
      (quditTensorPow_proj_decomp isQutritStabilizer_proj_suffix ⟨![0], h3_nonzero_entry⟩)
      hzar
  refine ⟨h3_not_stabilizer.2, n₀, c, hn₀, hc, ?_⟩
  intro m R hm hdec
  exact hbd m R hm hdec

/-- **`[T1] + [T3]` Qutrit `|T_3⟩` State Exponential Exact Stabilizer Rank Lower Bound (`3^{Ω(m)}`)**. -/
theorem t3_exact_stab_rank_exp_lower_bound (ax : EuclideanStarAxioms)
    (plat : QuditBFGPlatform 3 ax IsQutritStabilizer)
    (hzar : ∀ h₀ : ℕ, 1 ≤ h₀ → ZariskiDenseCliffordGadgets 3 1 ax IsQutritStabilizer plat h₀ T3State) :
    ¬ IsQutritStabilizer 1 T3State ∧
    ∃ (n₀ : ℕ) (c : ℝ), 1 ≤ n₀ ∧ 0 < c ∧
      ∀ (m R : ℕ), n₀ ≤ m →
        StabilizerDecompQutrit (m * 1) (quditTensorPow T3State m) R →
        (3 : ℝ) ^ (c * (m : ℝ)) ≤ (R : ℝ) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n₀, c, hn₀, hc, hbd⟩ :=
    exact_stab_rank_exp_lower_bound 3 1 ax IsQutritStabilizer plat T3State
      (quditTensorPow_proj_decomp isQutritStabilizer_proj_suffix ⟨![0], t3_nonzero_entry⟩)
      hzar
  refine ⟨t3_not_stabilizer.2, n₀, c, hn₀, hc, ?_⟩
  intro m R hm hdec
  exact hbd m R hm hdec

end QuditStabilizerRank
