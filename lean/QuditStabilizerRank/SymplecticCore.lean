import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases

/-!
# `[T1]` Alternating Bilinear Forms: Even Symplectic Rank over Any Field

This module proves unconditionally that the rank of any alternating bilinear form
`B.IsAlt` (`∀ v, B v v = 0`) on a finite-dimensional vector space over an arbitrary field `K`
(including `char K = 2`, e.g. `ZMod 2`) is even (`even_finrank_range_of_isAlt`,
`two_dvd_finrank_range_of_isAlt`).
-/

noncomputable section

namespace QuditStabilizerRank

open LinearMap Submodule Module

section AlternatingEvenRank

private lemma ker_restrict_compl_equiv {K : Type*} [Field K] {W : Type*}
    [AddCommGroup W] [Module K W] {B : LinearMap.BilinForm K W} (hAlt : B.IsAlt)
    {H : Submodule K W} (_hH : (B.restrict H).Nondegenerate)
    (hCompl : IsCompl H (B.orthogonal H)) :
    Nonempty ((LinearMap.ker B) ≃ₗ[K] (LinearMap.ker (B.restrict (B.orthogonal H)))) := by
  have hRefl : B.IsRefl := hAlt.isRefl
  have hmem_orth : ∀ v ∈ LinearMap.ker B, v ∈ B.orthogonal H := by
    intro v hv u _
    rw [LinearMap.mem_ker] at hv
    exact hRefl.eq_zero (by rw [hv, LinearMap.zero_apply])
  refine ⟨{
    toFun := fun ⟨v, hv⟩ => ⟨⟨v, hmem_orth v hv⟩, by
      rw [LinearMap.mem_ker]
      ext ⟨w, _⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        LinearMap.zero_apply]
      rw [LinearMap.mem_ker] at hv
      rw [hv, LinearMap.zero_apply]⟩
    invFun := fun ⟨⟨z, hz⟩, hker⟩ => ⟨z, by
      rw [LinearMap.mem_ker]
      ext w
      obtain ⟨h, u, hh, hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hCompl.codisjoint w
      rw [B.add_right, LinearMap.zero_apply]
      have hzh : B z h = 0 := hRefl.eq_zero (hz h hh)
      have hzu : B z u = 0 := by
        rw [LinearMap.mem_ker] at hker
        have := LinearMap.congr_fun hker ⟨u, hu⟩
        simpa [LinearMap.BilinForm.restrict_apply] using this
      rw [hzh, hzu, add_zero]⟩
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl
    map_smul' := fun _ ⟨_, _⟩ => rfl
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  }⟩

private lemma exists_hyperbolic_pair_finrank {K : Type*} [Field K] {W : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {B : LinearMap.BilinForm K W}
    (hAlt : B.IsAlt) {x y : W} (hxy : B x y ≠ 0) :
    let y' := (B x y)⁻¹ • y
    let H : Submodule K W := (K ∙ x) ⊔ (K ∙ y')
    (B.restrict H).Nondegenerate ∧ Module.finrank K H = 2 := by
  intro y' H
  have hxy1 : B x y' = 1 := by
    dsimp [y']
    rw [B.smul_right, inv_mul_cancel₀ hxy]
  have hyx1 : B y' x = -1 := by
    rw [← hAlt.neg_eq x y', hxy1]
  have hxx : B x x = 0 := hAlt.self_eq_zero x
  have hyy : B y' y' = 0 := hAlt.self_eq_zero y'
  have h_coeff : ∀ a b : K, a • x + b • y' = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 : B (a • x + b • y') y' = 0 := by rw [hab, B.zero_left]
    rw [B.add_left, B.smul_left, B.smul_left, hxy1, hyy, mul_one, mul_zero, add_zero] at h1
    have h2 : B (a • x + b • y') x = 0 := by rw [hab, B.zero_left]
    rw [B.add_left, B.smul_left, B.smul_left, hxx, hyx1, mul_zero, zero_add] at h2
    have hb0 : b = 0 := by
      have : -(b * 1) = 0 := by simpa using h2
      simpa using this
    exact ⟨h1, hb0⟩
  have hH_decomp : ∀ v ∈ H, ∃ a b : K, v = a • x + b • y' := by
    intro v hv
    change v ∈ (K ∙ x) ⊔ (K ∙ y') at hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨u, hu, w, hw, rfl⟩
    rw [Submodule.mem_span_singleton] at hu hw
    rcases hu with ⟨a, rfl⟩
    rcases hw with ⟨b, rfl⟩
    exact ⟨a, b, rfl⟩
  have hNondeg : (B.restrict H).Nondegenerate := by
    have hLeft : (B.restrict H).SeparatingLeft := by
      intro ⟨v, hv⟩ hzero
      rcases hH_decomp v hv with ⟨a, b, rfl⟩
      have hxH : x ∈ H := Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
      have hyH : y' ∈ H := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y')
      have hvy : B (a • x + b • y') y' = 0 := by
        simpa [LinearMap.BilinForm.restrict_apply] using hzero ⟨y', hyH⟩
      have hvx : B (a • x + b • y') x = 0 := by
        simpa [LinearMap.BilinForm.restrict_apply] using hzero ⟨x, hxH⟩
      rw [B.add_left, B.smul_left, B.smul_left, hxy1, hyy, mul_one, mul_zero, add_zero] at hvy
      rw [B.add_left, B.smul_left, B.smul_left, hxx, hyx1, mul_zero, zero_add] at hvx
      have hb0 : b = 0 := by simpa using hvx
      subst hvy; subst hb0
      simp
    exact ⟨hLeft, fun ⟨v, hv⟩ hzero => hLeft ⟨v, hv⟩ fun ⟨w, hw⟩ =>
      hAlt.isRefl.eq_zero (hzero ⟨w, hw⟩)⟩
  have hli : LinearIndependent K ![x, y'] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : c 0 • x + c 1 • y' = 0 := by
      simpa [Fin.sum_univ_two] using hc
    rcases h_coeff (c 0) (c 1) hc' with ⟨h0, h1⟩
    fin_cases i <;> assumption
  have hspan : Submodule.span K (Set.range ![x, y']) = H := by
    dsimp only [H]
    ext v
    simp only [Set.range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hv
      have hsub : Submodule.span K {z | x = z ∨ y' = z} ≤ (K ∙ x) ⊔ (K ∙ y') := by
        rw [Submodule.span_le]
        rintro z (h1 | h2)
        · rw [← h1]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        · rw [← h2]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      exact hsub hv
    · intro hv
      rcases hH_decomp v hv with ⟨a, b, rfl⟩
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_) <;>
        exact Submodule.subset_span (by simp)
  have hdim : Module.finrank K H = 2 := by
    let bH : Basis (Fin 2) K H := (Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis bH
  exact ⟨hNondeg, hdim⟩

/-- The rank of any alternating bilinear form (`∀ v, B v v = 0`) on a finite-dimensional
vector space over any field `K` (including `char K = 2`) is even. -/
theorem even_finrank_range_of_isAlt {K : Type*} [Field K] :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W), Module.finrank K W = n → B.IsAlt →
    Even (Module.finrank K (LinearMap.range B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ B hdim hAlt
    by_cases hzero : ∀ x y : W, B x y = 0
    · have hr : LinearMap.range B = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        ext y
        exact hzero x y
      rw [hr, finrank_bot]
      exact Even.zero
    · push Not at hzero
      rcases hzero with ⟨x, y, hxy⟩
      set y' := (B x y)⁻¹ • y
      set H : Submodule K W := (K ∙ x) ⊔ (K ∙ y')
      obtain ⟨hNondegH, hdimH⟩ := exists_hyperbolic_pair_finrank hAlt hxy
      change Module.finrank K H = 2 at hdimH
      have hCompl : IsCompl H (B.orthogonal H) :=
        LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hAlt.isRefl hNondegH
      have hdim_sum : Module.finrank K H + Module.finrank K (B.orthogonal H) = Module.finrank K W := by
        have := Submodule.finrank_sup_add_finrank_inf_eq H (B.orthogonal H)
        rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
        exact this.symm
      have hdim_orth : Module.finrank K (B.orthogonal H) < n := by
        rw [← hdim_sum, hdimH] at hdim
        omega
      have hAlt_orth : (B.restrict (B.orthogonal H)).IsAlt := fun v => hAlt.self_eq_zero v.1
      have hIH := ih (Module.finrank K (B.orthogonal H)) hdim_orth (B.restrict (B.orthogonal H)) rfl hAlt_orth
      obtain ⟨eKer⟩ := ker_restrict_compl_equiv hAlt hNondegH hCompl
      have hker_eq : Module.finrank K (LinearMap.ker B) =
          Module.finrank K (LinearMap.ker (B.restrict (B.orthogonal H))) := eKer.finrank_eq
      have hrn_W := LinearMap.finrank_range_add_finrank_ker B
      have hrn_O := LinearMap.finrank_range_add_finrank_ker (B.restrict (B.orthogonal H))
      have hrange_eq : Module.finrank K (LinearMap.range B) =
          2 + Module.finrank K (LinearMap.range (B.restrict (B.orthogonal H))) := by
        omega
      rw [hrange_eq]
      exact Even.add ⟨1, rfl⟩ hIH

theorem two_dvd_finrank_range_of_isAlt {K : Type*} [Field K] {W : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hAlt : B.IsAlt) :
    2 ∣ Module.finrank K (LinearMap.range B) :=
  even_iff_two_dvd.mp (even_finrank_range_of_isAlt (Module.finrank K W) B rfl hAlt)

end AlternatingEvenRank

end QuditStabilizerRank
