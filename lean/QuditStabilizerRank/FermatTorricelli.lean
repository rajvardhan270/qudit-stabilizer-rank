import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# `[T1]` Euclidean vs. Metric / CAT(0) Fermat–Torricelli Gap (`√3 > 3/2`)

This module provides a self-contained `[T1]` Lean 4 formalization of:
* `euclidean_equilateral_fermat_torricelli`: For a unit-side equilateral triangle in any real
  inner product space, `∑ d(p, v_i)^2 ≥ 1` and `∑ d(p, v_i) ≥ √3`.
* `metric_equilateral_fermat_torricelli`: In any general metric space, a unit equilateral triangle
  satisfies only `∑ d ≥ 3/2` and `∑ d^2 ≥ 3/4`.
* `Tripod4` & `tripod4_attains_three_halves`: Concrete 4-point metric tripod witnessing exact
  equality `3/2`.
* `fermat_torricelli_gap`: Strictly positive gap `3/2 < √3`.
-/

noncomputable section

namespace QuditStabilizerRank

section FermatTorricelli

/-- **`[T1]` Euclidean Equilateral Fermat–Torricelli Bound**:
For a unit-side equilateral triangle `(v₀, v₁, v₂)` in any real inner product space,
`∑ d(p, v_i)^2 ≥ 1` and `∑ d(p, v_i) ≥ √3`. -/
theorem euclidean_equilateral_fermat_torricelli {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v₀ v₁ v₂ p : E)
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h20 : dist v₂ v₀ = 1) :
    (1 : ℝ) ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 ∧
    Real.sqrt 3 ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
  let g : E := (1 / 3 : ℝ) • (v₀ + v₁ + v₂)
  have hsum_sq (u₀ u₁ u₂ : E) :
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) - ‖u₀ + u₁ + u₂‖ ^ 2 =
        ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_sub_sq_real]
    have h01' := real_inner_comm u₁ u₀
    have h12' := real_inner_comm u₂ u₁
    have h20' := real_inner_comm u₀ u₂
    have hadd : @inner ℝ E _ (u₀ + u₁) u₂ = @inner ℝ E _ u₀ u₂ + @inner ℝ E _ u₁ u₂ :=
      inner_add_left u₀ u₁ u₂
    linarith [hadd, h01', h12', h20']
  have h01' : ‖(p - v₀) - (p - v₁)‖ ^ 2 = 1 := by
    have heq : (p - v₀) - (p - v₁) = v₁ - v₀ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h01]; norm_num
  have h12' : ‖(p - v₁) - (p - v₂)‖ ^ 2 = 1 := by
    have heq : (p - v₁) - (p - v₂) = v₂ - v₁ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h12]; norm_num
  have h20' : ‖(p - v₂) - (p - v₀)‖ ^ 2 = 1 := by
    have heq : (p - v₂) - (p - v₀) = v₀ - v₂ := by abel
    rw [heq, ← dist_eq_norm, dist_comm, h20]; norm_num
  have h_id := hsum_sq (p - v₀) (p - v₁) (p - v₂)
  rw [h01', h12', h20'] at h_id
  have hsq_lb : 1 ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 := by
    simp only [dist_eq_norm]
    have h0 : 0 ≤ ‖(p - v₀) + (p - v₁) + (p - v₂)‖ ^ 2 := sq_nonneg _
    linarith
  have hg_sq (a b c : E) (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1) :
      ‖(1 / 3 : ℝ) • (a + b + c) - a‖ ^ 2 = 1 / 3 := by
    have h3 : (3 : ℝ) • ((1 / 3 : ℝ) • (a + b + c) - a) = (b - a) + (c - a) := by module
    have hn : ‖(3 : ℝ) • ((1 / 3 : ℝ) • (a + b + c) - a)‖ ^ 2 = 3 := by
      rw [h3, norm_add_sq_real (b - a) (c - a)]
      have h_eq1 : ‖b - a‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hab]; norm_num
      have h_eq2 : ‖c - a‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hac]; norm_num
      have h_sub : ‖(b - a) - (c - a)‖ ^ 2 = 1 := by
        have : (b - a) - (c - a) = b - c := by abel
        rw [this, ← dist_eq_norm, hbc]; norm_num
      rw [norm_sub_sq_real (b - a) (c - a)] at h_sub
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow] at hn
    linarith
  have hg0 : ‖g - v₀‖ ^ 2 = 1 / 3 :=
    hg_sq v₀ v₁ v₂ h01 (by rw [dist_comm]; exact h20) h12
  have hg1 : ‖g - v₁‖ ^ 2 = 1 / 3 := by
    have hg_eq : (1 / 3 : ℝ) • (v₁ + v₀ + v₂) = g := by dsimp [g]; rw [add_comm v₁ v₀]
    rw [← hg_eq]
    exact hg_sq v₁ v₀ v₂ (by rw [dist_comm]; exact h01) h12 (by rw [dist_comm]; exact h20)
  have hg2 : ‖g - v₂‖ ^ 2 = 1 / 3 := by
    have hg_eq : (1 / 3 : ℝ) • (v₂ + v₀ + v₁) = g := by dsimp [g]; rw [add_right_comm v₂ v₀ v₁]; module
    rw [← hg_eq]
    exact hg_sq v₂ v₀ v₁ h20 (by rw [dist_comm]; exact h12) h01
  have hid_sum : ‖g - v₀‖ ^ 2 + ‖g - v₁‖ ^ 2 + ‖g - v₂‖ ^ 2 =
      @inner ℝ E _ (g - v₀) (p - v₀) + @inner ℝ E _ (g - v₁) (p - v₁) +
      @inner ℝ E _ (g - v₂) (p - v₂) := by
    have hz : (g - v₀) + (g - v₁) + (g - v₂) = 0 := by dsimp [g]; module
    have h0 : ‖g - v₀‖ ^ 2 = @inner ℝ E _ (g - v₀) (g - p) + @inner ℝ E _ (g - v₀) (p - v₀) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]; congr 1; abel
    have h1 : ‖g - v₁‖ ^ 2 = @inner ℝ E _ (g - v₁) (g - p) + @inner ℝ E _ (g - v₁) (p - v₁) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]; congr 1; abel
    have h2 : ‖g - v₂‖ ^ 2 = @inner ℝ E _ (g - v₂) (g - p) + @inner ℝ E _ (g - v₂) (p - v₂) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]; congr 1; abel
    have h_zero : @inner ℝ E _ (g - v₀) (g - p) + @inner ℝ E _ (g - v₁) (g - p) +
        @inner ℝ E _ (g - v₂) (g - p) = 0 := by
      rw [← inner_add_left, ← inner_add_left, hz, inner_zero_left]
    linarith
  have hcs0 : @inner ℝ E _ (g - v₀) (p - v₀) ≤ ‖g - v₀‖ * dist p v₀ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hcs1 : @inner ℝ E _ (g - v₁) (p - v₁) ≤ ‖g - v₁‖ * dist p v₁ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hcs2 : @inner ℝ E _ (g - v₂) (p - v₂) ≤ ‖g - v₂‖ * dist p v₂ := by
    rw [dist_eq_norm]; exact real_inner_le_norm _ _
  have hn0 : ‖g - v₀‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg0, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hn1 : ‖g - v₁‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg1, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hn2 : ‖g - v₂‖ = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg2, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h1_le : 1 ≤ (1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂) := by
    calc
      1 = ‖g - v₀‖ ^ 2 + ‖g - v₁‖ ^ 2 + ‖g - v₂‖ ^ 2 := by rw [hg0, hg1, hg2]; norm_num
      _ = @inner ℝ E _ (g - v₀) (p - v₀) + @inner ℝ E _ (g - v₁) (p - v₁) +
          @inner ℝ E _ (g - v₂) (p - v₂) := hid_sum
      _ ≤ ‖g - v₀‖ * dist p v₀ + ‖g - v₁‖ * dist p v₁ + ‖g - v₂‖ * dist p v₂ := by
        linarith [hcs0, hcs1, hcs2]
      _ = (1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂) := by
        rw [hn0, hn1, hn2]; ring
  have hs3 : Real.sqrt 3 ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1_le hs3_pos.le
    have hcan : Real.sqrt 3 * ((1 / Real.sqrt 3) * (dist p v₀ + dist p v₁ + dist p v₂)) =
        dist p v₀ + dist p v₁ + dist p v₂ := by
      field_simp [hs3_pos.ne']
    rw [mul_one, hcan] at hmul
    exact hmul
  exact ⟨hsq_lb, hs3⟩

/-- **`[T1]` General Metric / `CAT(0)` Fermat–Torricelli Bound**:
Without Euclidean flatness, a unit equilateral triangle satisfies only `∑ d ≥ 3/2` and `∑ d^2 ≥ 3/4`. -/
theorem metric_equilateral_fermat_torricelli {X : Type*} [MetricSpace X]
    (v₀ v₁ v₂ p : X)
    (h01 : 1 ≤ dist v₀ v₁) (h12 : 1 ≤ dist v₁ v₂) (h20 : 1 ≤ dist v₂ v₀) :
    (3 / 4 : ℝ) ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 ∧
    (3 / 2 : ℝ) ≤ dist p v₀ + dist p v₁ + dist p v₂ := by
  have t01 : dist v₀ v₁ ≤ dist p v₀ + dist p v₁ := by
    rw [dist_comm p v₀]; exact dist_triangle v₀ p v₁
  have t12 : dist v₁ v₂ ≤ dist p v₁ + dist p v₂ := by
    rw [dist_comm p v₁]; exact dist_triangle v₁ p v₂
  have t20 : dist v₂ v₀ ≤ dist p v₂ + dist p v₀ := by
    rw [dist_comm p v₂]; exact dist_triangle v₂ p v₀
  have hlin : (3 / 2 : ℝ) ≤ dist p v₀ + dist p v₁ + dist p v₂ := by linarith
  have hsq : (3 / 4 : ℝ) ≤ dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 := by
    have h1 : (3 / 2 : ℝ) ^ 2 ≤ (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlin 2
    have h2 : (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 ≤
        3 * (dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2) := by
      have s01 : 0 ≤ (dist p v₀ - dist p v₁) ^ 2 := sq_nonneg _
      have s12 : 0 ≤ (dist p v₁ - dist p v₂) ^ 2 := sq_nonneg _
      have s20 : 0 ≤ (dist p v₂ - dist p v₀) ^ 2 := sq_nonneg _
      linarith [show 3 * (dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2) -
        (dist p v₀ + dist p v₁ + dist p v₂) ^ 2 =
        (dist p v₀ - dist p v₁) ^ 2 + (dist p v₁ - dist p v₂) ^ 2 + (dist p v₂ - dist p v₀) ^ 2 by ring]
    linarith
  exact ⟨hsq, hlin⟩

/-- Concrete 4-point metric tripod (`leaves 0,1,2` at mutual distance `1`, center `3` at `1/2`),
witnessing exact equality `3/2` for the metric Fermat–Torricelli minimum. -/
structure Tripod4 where
  val : Fin 4
  deriving DecidableEq

instance : MetricSpace Tripod4 where
  dist x y :=
    if x = y then 0
    else if x.val = 3 ∨ y.val = 3 then (1 / 2 : ℝ)
    else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h', or_comm]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have : (if x.val = 3 ∨ y.val = 3 then (1 / 2 : ℝ) else 1) = 0 := by simpa [hne] using h
    split_ifs at this <;> norm_num at this
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]; split_ifs <;> norm_num
        · simp only [if_neg hxy, if_neg hyz, if_neg hxz]
          split_ifs <;> norm_num
  edist_dist x y := by
    simp only [ENNReal.ofReal]
    congr 1
    ext
    simp
    split_ifs <;> norm_num

theorem tripod4_attains_three_halves :
    let v₀ : Tripod4 := ⟨0⟩
    let v₁ : Tripod4 := ⟨1⟩
    let v₂ : Tripod4 := ⟨2⟩
    let p  : Tripod4 := ⟨3⟩
    dist v₀ v₁ = 1 ∧ dist v₁ v₂ = 1 ∧ dist v₂ v₀ = 1 ∧
    dist p v₀ + dist p v₁ + dist p v₂ = 3 / 2 ∧
    dist p v₀ ^ 2 + dist p v₁ ^ 2 + dist p v₂ ^ 2 = 3 / 4 := by
  have h01 : dist (⟨0⟩ : Tripod4) ⟨1⟩ = 1 := by simp [dist]
  have h12 : dist (⟨1⟩ : Tripod4) ⟨2⟩ = 1 := by simp [dist]
  have h20 : dist (⟨2⟩ : Tripod4) ⟨0⟩ = 1 := by simp [dist]
  have hp0 : dist (⟨3⟩ : Tripod4) ⟨0⟩ = 1 / 2 := by simp [dist]
  have hp1 : dist (⟨3⟩ : Tripod4) ⟨1⟩ = 1 / 2 := by simp [dist]
  have hp2 : dist (⟨3⟩ : Tripod4) ⟨2⟩ = 1 / 2 := by simp [dist]
  refine ⟨h01, h12, h20, ?_, ?_⟩ <;> rw [hp0, hp1, hp2] <;> norm_num

/-- Strictly positive CAT(0)/Euclidean gap `√3 > 3/2`. -/
theorem fermat_torricelli_gap : (3 / 2 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end FermatTorricelli

end QuditStabilizerRank
