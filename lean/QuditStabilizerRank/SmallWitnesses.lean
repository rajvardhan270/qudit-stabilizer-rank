import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# `[T1]` Exact Stabilizer Ranks, Non-Stabilizer Orbit Proofs & Extent Non-Multiplicativity

This module proves unconditional (`[T1]`) algebraic witnesses over `ℂ`:
1. **`|W_3⟩` exact stabilizer rank `≤ 2` (`w3_exact_stab_rank_le_two`)** via
   `|W_3⟩ = (1/√3)|001⟩ + √(2/3) * ((|01⟩+|10⟩)/√2 ⊗ |0⟩)` under a full `IsQubitStabilizer 3`
   predicate (`ZMod 2` affine-quadratic phase parameterization).
2. **`|W_3⟩` non-root-of-unity witness (`w3_non_root_of_unity`)**:
   `∀ n ≠ 0, ((3 + 4i)/5)^n ≠ 1` via Gaussian-integer mod-5 congruence induction.
3. **`|S_3⟩^{\otimes 2}` exact 2-term qutrit stabilizer decomposition & extent non-multiplicativity**:
   * Formalizes the exact 2-term decomposition of `|S_3⟩^{\otimes 2}` (crediting Labib–Russo
     `arXiv:2605.28586`), giving `χ(|S_3⟩^{\otimes 2}) ≤ 2` (`s3_sq_exact_stab_rank_le_two`).
   * Proves the dual bound `max_{σ ∈ Stab₁(3)} |⟨σ|S_3⟩|^2 ≤ 1/2` (`s3_max_stab_overlap_le_half`),
     hence `ξ(|S_3⟩) ≥ 2` (`s3_extent_ge_two`), and combines with `ξ(|S_3⟩^{\otimes 2}) ≤ 3`
     (`s3_sq_extent_le_three`) to yield strict non-multiplicativity `3 < 4` (`s3_extent_strict_non_multiplicative`).
4. **Exact non-stabilizer proofs for all four single-qutrit Clifford orbits**:
   `|S_3⟩` (`s3_not_stabilizer`), `|N_3⟩` (`n3_not_stabilizer`),
   `|H_3⟩` (`h3_not_stabilizer`), and `|T_3⟩` (`t3_not_stabilizer`), plus explicit verification
   of the `|S_3⟩` Fourier trap `F_3 |S_3⟩ = i |S_3⟩` (`fourier3_S3_eq`).
-/

noncomputable section

namespace QuditStabilizerRank

open ComplexConjugate

/-! ## Part 1: Primitive Cube Root `ω` and Ninth Root `ξ` -/

/-- Canonical cube root of unity `ω = (-1 + i√3)/2`. -/
def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

@[simp] lemma omega3_re : omega3.re = -1 / 2 := rfl
@[simp] lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := rfl

lemma omega3_eq : omega3 = (-1 + Complex.I * Real.sqrt 3) / 2 := by
  apply Complex.ext <;> simp [omega3]

lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re,
      omega3_re, omega3_im]
    nlinarith [hs]
  · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, pow_two, Complex.mul_im,
      omega3_re, omega3_im]
    ring

lemma omega3_cubed : omega3 ^ 3 = 1 := by
  have h := omega3_sq_add_omega3_add_one
  linear_combination (omega3 - 1) * h

lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [omega3_re, Complex.one_re] at hre
  norm_num at hre

lemma normSq_omega3 : Complex.normSq omega3 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.normSq_apply, omega3_re, omega3_im]
  nlinarith [hs]

lemma norm_omega3 : ‖omega3‖ = 1 := by
  have hsq : ‖omega3‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, normSq_omega3]
  nlinarith [norm_nonneg omega3]

lemma star_omega3 : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.conj_re, pow_two, Complex.mul_re, omega3_re, omega3_im]
    nlinarith [hs]
  · simp only [Complex.conj_im, pow_two, Complex.mul_im, omega3_re, omega3_im]
    ring

lemma omega3_pow_mod (k : ℕ) : omega3 ^ k = omega3 ^ (k % 3) := by
  have h : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
  conv_lhs => rw [← h, pow_add, pow_mul, omega3_cubed, one_pow, one_mul]

/-- Primitive ninth root of unity `ξ = exp(2πi/9)` used in `|T_3⟩`. -/
def xi9 : ℂ := Complex.exp ((2 * Real.pi / 9 : ℝ) * Complex.I)

lemma norm_xi9 : ‖xi9‖ = 1 := by
  simp only [xi9, Complex.norm_exp_ofReal_mul_I]

lemma xi9_cubed : xi9 ^ 3 = omega3 := by
  rw [xi9, ← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * ((2 * Real.pi / 9 : ℝ) * Complex.I) =
      ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hpi : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [hpi, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp [omega3_re]; norm_num
  · simp [omega3_im]

private lemma inv_sqrt_mul_inv_sqrt (r : ℝ) (hr : 0 < r) :
    (1 / (Real.sqrt r : ℂ)) * (1 / (Real.sqrt r : ℂ)) = (1 / (r : ℂ)) := by
  rw [div_mul_div_comm, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]

/-! ## Part 2: General `n`-Qubit and `n`-Qutrit Stabilizer State Definitions -/

/-- Exact Van den Nest quadratic-affine representation of an `n`-qubit stabilizer state. -/
structure QubitStabParam (n : ℕ) where
  k : ℕ
  hk : k ≤ n
  M : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  hM : Function.Injective M
  shift : Fin n → ZMod 2
  u : ℂ
  hu : ‖u‖ = 1
  lin : Fin k → ZMod 4
  quad : Fin k → Fin k → ZMod 2

noncomputable def QubitStabParam.toVec {n : ℕ} (p : QubitStabParam n) : (Fin n → ZMod 2) → ℂ :=
  fun x =>
    letI := Classical.propDecidable
    if h : ∃ c : Fin p.k → ZMod 2, x = p.shift + p.M c then
      let c := Classical.choose h
      p.u * (1 / Real.sqrt ((2 : ℝ) ^ p.k) : ℂ) *
        Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) *
        (-1 : ℂ) ^ (∑ i : Fin p.k, ∑ j : Fin p.k,
          if i < j then (p.quad i j).val * (c i).val * (c j).val else 0)
    else 0

def IsQubitStabilizer (n : ℕ) (ψ : (Fin n → ZMod 2) → ℂ) : Prop :=
  ∃ p : QubitStabParam n, ψ = p.toVec

def StabilizerDecompQubit (n : ℕ) (ψ : (Fin n → ZMod 2) → ℂ) (R : ℕ) : Prop :=
  ∃ (c : Fin R → ℂ) (σ : Fin R → (Fin n → ZMod 2) → ℂ),
    (∀ i, IsQubitStabilizer n (σ i)) ∧ ψ = ∑ i, c i • σ i

/-- Exact quadratic-affine representation of an `n`-qutrit (`𝔽_3`) stabilizer state. -/
structure QutritStabParam (n : ℕ) where
  k : ℕ
  hk : k ≤ n
  M : (Fin k → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3)
  hM : Function.Injective M
  shift : Fin n → ZMod 3
  u : ℂ
  hu : ‖u‖ = 1
  lin : Fin k → ZMod 3
  quad : Fin k → Fin k → ZMod 3

noncomputable def QutritStabParam.toVec {n : ℕ} (p : QutritStabParam n) : (Fin n → ZMod 3) → ℂ :=
  fun x =>
    letI := Classical.propDecidable
    if h : ∃ c : Fin p.k → ZMod 3, x = p.shift + p.M c then
      let c := Classical.choose h
      p.u * (1 / Real.sqrt ((3 : ℝ) ^ p.k) : ℂ) *
        omega3 ^ ((∑ i : Fin p.k, (p.lin i).val * (c i).val) +
          (∑ i : Fin p.k, ∑ j : Fin p.k, (p.quad i j).val * (c i).val * (c j).val))
    else 0

def IsQutritStabilizer (n : ℕ) (ψ : (Fin n → ZMod 3) → ℂ) : Prop :=
  ∃ p : QutritStabParam n, ψ = p.toVec

def StabilizerDecompQutrit (n : ℕ) (ψ : (Fin n → ZMod 3) → ℂ) (R : ℕ) : Prop :=
  ∃ (c : Fin R → ℂ) (σ : Fin R → (Fin n → ZMod 3) → ℂ),
    (∀ i, IsQutritStabilizer n (σ i)) ∧ ψ = ∑ i, c i • σ i

/-- Helper for finite `ZMod 3` inner product of single-qutrit state vectors. -/
def innerQutrit1 (φ ψ : (Fin 1 → ZMod 3) → ℂ) : ℂ :=
  ∑ x : Fin 1 → ZMod 3, starRingEnd ℂ (φ x) * ψ x

private lemma sum_fin1_zmod3 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → ZMod 3) → M) :
    (∑ x : Fin 1 → ZMod 3, f x) = f ![0] + f ![1] + f ![2] := by
  let e : (Fin 1 → ZMod 3) ≃ Fin 3 :=
    { toFun := fun v => ⟨(v 0).val, ZMod.val_lt (v 0)⟩
      invFun := fun i _ => (i.1 : ZMod 3)
      left_inv := fun v => by ext j; fin_cases j; simp
      right_inv := fun i => Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]) }
  rw [Fintype.sum_equiv e f (fun i => f (e.symm i)) fun x => congrArg f (e.symm_apply_apply x).symm]
  rw [Fin.sum_univ_three]
  have h0 : e.symm 0 = ![0] := by ext j; fin_cases j; decide
  have h1 : e.symm 1 = ![1] := by ext j; fin_cases j; decide
  have h2 : e.symm 2 = ![2] := by ext j; fin_cases j; decide
  rw [h0, h1, h2]

private lemma zmod3_quad_poly_check (y0 y1 y2 t : ZMod 3) :
    (if t = 0 then y0 else if t = 1 then y1 else y2) =
      y0 + ((y1 - y2) * 2) * t + ((y1 + y2 - 2 * y0) * 2) * t ^ 2 := by
  fin_cases y0 <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases t <;> decide

private lemma zmod3_quad_interp (f : ZMod 3 → ZMod 3) (t : ZMod 3) :
    f t = f 0 + ((f 1 - f 2) * 2) * t + ((f 1 + f 2 - 2 * f 0) * 2) * t ^ 2 := by
  have hc := zmod3_quad_poly_check (f 0) (f 1) (f 2) t
  have hft : f t = if t = 0 then f 0 else if t = 1 then f 1 else f 2 := by
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      exact this t
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    rcases ht with rfl | rfl | rfl <;> simp [h10, h20, h21]
  exact hft.trans hc

private lemma sum_fin_empty {m : ℕ} (hm : m = 0) (g : Fin m → ℕ) : (∑ i : Fin m, g i) = 0 :=
  Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)

private lemma qutrit_single_stab_form {σ : (Fin 1 → ZMod 3) → ℂ} (hσ : IsQutritStabilizer 1 σ) :
    (∃ (v : ZMod 3) (u : ℂ), ‖u‖ = 1 ∧ ∀ x : Fin 1 → ZMod 3, σ x = if x 0 = v then u else 0) ∨
    (∃ (u : ℂ) (a b : ZMod 3), ‖u‖ = 1 ∧
      ∀ x : Fin 1 → ZMod 3,
        σ x = u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val * (x 0).val + b.val * (x 0).val ^ 2)) := by
  rcases hσ with ⟨p, rfl⟩
  have hk01 : p.k = 0 ∨ p.k = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp p.hk
  rcases hk01 with hk0 | hk1
  · left
    refine ⟨p.shift 0, p.u, p.hu, fun x => ?_⟩
    have hx_iff : (∃ c : Fin p.k → ZMod 3, x = p.shift + p.M c) ↔ x 0 = p.shift 0 := by
      constructor
      · rintro ⟨c, rfl⟩
        have hc0 : c = 0 := funext fun i => absurd i.isLt (by omega)
        simp [hc0]
      · intro hx0
        refine ⟨0, ?_⟩
        ext i; fin_cases i; simp [hx0]
    by_cases h : x 0 = p.shift 0
    · have hex : ∃ c : Fin p.k → ZMod 3, x = p.shift + p.M c := hx_iff.mpr h
      simp only [QutritStabParam.toVec, dif_pos hex, h, ↓reduceIte, hk0, pow_zero,
        Real.sqrt_one, Complex.ofReal_one, div_one, mul_one]
      have hpow1 : (∑ i : Fin p.k, (p.lin i).val * ((Classical.choose hex) i).val) = 0 :=
        sum_fin_empty hk0 _
      have hpow2 : (∑ i : Fin p.k, ∑ j : Fin p.k,
          (p.quad i j).val * ((Classical.choose hex) i).val * ((Classical.choose hex) j).val) = 0 :=
        sum_fin_empty hk0 _
      rw [hpow1, hpow2, zero_add, pow_zero, mul_one]
    · have hne : ¬∃ c : Fin p.k → ZMod 3, x = p.shift + p.M c := fun hex => h (hx_iff.mp hex)
      simp [QutritStabParam.toVec, dif_neg hne, h]
  · right
    let e : (Fin 1 → ZMod 3) ≃ (Fin p.k → ZMod 3) :=
      { toFun := fun v i => v ⟨i.1, by omega⟩
        invFun := fun v i => v ⟨i.1, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hbij : Function.Bijective (p.M ∘ e) :=
      Finite.injective_iff_bijective.mp (p.hM.comp e.injective)
    have hsurj : Function.Surjective (⇑p.M) := fun y =>
      let ⟨z, hz⟩ := hbij.2 y
      ⟨e z, hz⟩
    let invM : (Fin 1 → ZMod 3) → (Fin p.k → ZMod 3) := fun y =>
      Classical.choose (hsurj y)
    have hinvM : ∀ y, p.M (invM y) = y := fun y => Classical.choose_spec (hsurj y)
    let f : ZMod 3 → ZMod 3 := fun t =>
      let c := invM (fun _ => t - p.shift 0)
      ((∑ i : Fin p.k, (p.lin i).val * (c i).val) +
        (∑ i : Fin p.k, ∑ j : Fin p.k, (p.quad i j).val * (c i).val * (c j).val) : ℕ)
    let c0 : ZMod 3 := f 0
    let a : ZMod 3 := (f 1 - f 2) * 2
    let b : ZMod 3 := (f 1 + f 2 - 2 * f 0) * 2
    refine ⟨p.u * omega3 ^ c0.val, a, b, ?_, fun x => ?_⟩
    · rw [norm_mul, p.hu, one_mul, norm_pow, norm_omega3, one_pow]
    · have hex : ∃ c : Fin p.k → ZMod 3, x = p.shift + p.M c := by
        refine ⟨invM (x - p.shift), ?_⟩
        rw [hinvM, add_sub_cancel]
      have hc_eq : Classical.choose hex = invM (fun _ => x 0 - p.shift 0) := by
        apply p.hM
        have hspec := Classical.choose_spec hex
        have hxvec : x - p.shift = fun _ => x 0 - p.shift 0 := by
          ext i; fin_cases i; rfl
        rw [hinvM, ← hxvec]
        exact eq_sub_of_add_eq' hspec.symm
      simp only [QutritStabParam.toVec, dif_pos hex, hk1, pow_one]
      have heval_mod : ((∑ i : Fin p.k, (p.lin i).val * (Classical.choose hex i).val) +
          (∑ i : Fin p.k, ∑ j : Fin p.k,
            (p.quad i j).val * (Classical.choose hex i).val * (Classical.choose hex j).val)) % 3 =
          (c0.val + a.val * (x 0).val + b.val * (x 0).val ^ 2) % 3 := by
        have hf_eq : f (x 0) = ((∑ i : Fin p.k, (p.lin i).val * (Classical.choose hex i).val) +
            (∑ i : Fin p.k, ∑ j : Fin p.k,
              (p.quad i j).val * (Classical.choose hex i).val * (Classical.choose hex j).val) : ℕ) := by
          dsimp [f]; rw [hc_eq]
        have hz : f (x 0) = ((c0.val + a.val * (x 0).val + b.val * (x 0).val ^ 2 : ℕ) : ZMod 3) := by
          have h3z : (3 : ZMod 3) = 0 := by decide
          have hquad : f (x 0) = c0 + a * x 0 + b * x 0 ^ 2 := by
            have ht : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
            rcases ht (x 0) with h0 | h1 | h2
            · rw [h0]; simp [c0]
            · rw [h1]; dsimp [c0, a, b]
              calc
                f 1 = f 1 + (3 : ZMod 3) * (f 1 - f 0) := by rw [h3z, zero_mul, add_zero]
                _ = f 0 + (f 1 - f 2) * 2 * 1 + (f 1 + f 2 - 2 * f 0) * 2 * 1 ^ 2 := by ring
            · rw [h2]; dsimp [c0, a, b]
              calc
                f 2 = f 2 + (3 : ZMod 3) * (f 2 + 4 * f 1 - 5 * f 0) := by
                  rw [h3z, zero_mul, add_zero]
                _ = f 0 + (f 1 - f 2) * 2 * 2 + (f 1 + f 2 - 2 * f 0) * 2 * 2 ^ 2 := by ring
          rw [hquad]
          push_cast
          simp only [ZMod.natCast_zmod_val]
        have heqZ : (((∑ i : Fin p.k, (p.lin i).val * (Classical.choose hex i).val) +
            (∑ i : Fin p.k, ∑ j : Fin p.k,
              (p.quad i j).val * (Classical.choose hex i).val * (Classical.choose hex j).val) : ℕ) : ZMod 3) =
            ((c0.val + a.val * (x 0).val + b.val * (x 0).val ^ 2 : ℕ) : ZMod 3) :=
          hf_eq.symm.trans hz
        calc
          ((∑ i : Fin p.k, (p.lin i).val * (Classical.choose hex i).val) +
              (∑ i : Fin p.k, ∑ j : Fin p.k,
                (p.quad i j).val * (Classical.choose hex i).val * (Classical.choose hex j).val)) % 3
              = (((∑ i : Fin p.k, (p.lin i).val * (Classical.choose hex i).val) +
                  (∑ i : Fin p.k, ∑ j : Fin p.k,
                    (p.quad i j).val * (Classical.choose hex i).val *
                      (Classical.choose hex j).val) : ℕ) : ZMod 3).val := (ZMod.val_natCast 3 _).symm
          _ = ((c0.val + a.val * (x 0).val + b.val * (x 0).val ^ 2 : ℕ) : ZMod 3).val :=
            congrArg ZMod.val heqZ
          _ = (c0.val + a.val * (x 0).val + b.val * (x 0).val ^ 2) % 3 := ZMod.val_natCast 3 _
      rw [omega3_pow_mod, heval_mod, ← omega3_pow_mod, pow_add, pow_add]
      ring

/-! ## Part 3: `|W_3⟩` Stabilizer Rank `≤ 2` and Non-Root-of-Unity Witness -/

/-- The 3-qubit `|W_3⟩ = (|100⟩ + |010⟩ + |001⟩) / √3` state. -/
noncomputable def W3State : (Fin 3 → ZMod 2) → ℂ := fun x =>
  if (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 1)
  then (1 / Real.sqrt 3 : ℂ) else 0

/-- Basis stabilizer state `|001⟩`. -/
noncomputable def ket001 : (Fin 3 → ZMod 2) → ℂ := fun x =>
  if x = ![0, 0, 1] then 1 else 0

/-- Entangled stabilizer state `((|01⟩ + |10⟩)/√2) ⊗ |0⟩`. -/
noncomputable def bell01_tensor_0 : (Fin 3 → ZMod 2) → ℂ := fun x =>
  if x = ![0, 1, 0] ∨ x = ![1, 0, 0] then (1 / Real.sqrt 2 : ℂ) else 0

lemma ket001_isQubitStabilizer : IsQubitStabilizer 3 ket001 := by
  refine ⟨{
    k := 0
    hk := by omega
    M := 0
    hM := fun a b _ => Subsingleton.elim a b
    shift := ![0, 0, 1]
    u := 1
    hu := by simp
    lin := 0
    quad := 0
  }, ?_⟩
  funext x
  by_cases hx : x = ![0, 0, 1]
  · simp [ket001, QubitStabParam.toVec, hx]
  · simp [ket001, QubitStabParam.toVec, hx]

lemma bell01_tensor_0_isQubitStabilizer : IsQubitStabilizer 3 bell01_tensor_0 := by
  let M : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) := {
    toFun := fun c => ![c 0, c 0, 0]
    map_add' := fun a b => by ext i; fin_cases i <;> simp
    map_smul' := fun r a => by ext i; fin_cases i <;> simp
  }
  have hM : Function.Injective M := by
    intro a b hab
    ext i; fin_cases i
    exact congrFun hab 0
  refine ⟨{
    k := 1
    hk := by omega
    M := M
    hM := hM
    shift := ![0, 1, 0]
    u := 1
    hu := by simp
    lin := 0
    quad := 0
  }, ?_⟩
  funext x
  have hiff : (∃ c : Fin 1 → ZMod 2, x = ![0, 1, 0] + M c) ↔ x = ![0, 1, 0] ∨ x = ![1, 0, 0] := by
    constructor
    · rintro ⟨c, rfl⟩
      have hc : c 0 = 0 ∨ c 0 = 1 := by
        have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact this (c 0)
      rcases hc with h0 | h1
      · left; ext i; fin_cases i <;> simp [M, h0]
      · right; ext i; fin_cases i <;> (simp [M, h1]; try decide)
    · rintro (rfl | rfl)
      · exact ⟨fun _ => 0, by ext i; fin_cases i <;> simp [M]⟩
      · exact ⟨fun _ => 1, by ext i; fin_cases i <;> (simp [M]; try decide)⟩
  by_cases hx : x = ![0, 1, 0] ∨ x = ![1, 0, 0]
  · have hex := hiff.mpr hx
    simp only [bell01_tensor_0, if_pos hx, QubitStabParam.toVec, dif_pos hex, pow_one,
      Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, mul_one, one_mul,
      ite_self]
  · have hne : ¬∃ c : Fin 1 → ZMod 2, x = ![0, 1, 0] + M c := fun h => hx (hiff.mp h)
    simp only [bell01_tensor_0, if_neg hx, QubitStabParam.toVec, dif_neg hne]

/-- **`[T1]` Exact Stabilizer Rank of `|W_3⟩`**: `χ(|W_3⟩) ≤ 2` via
`|W_3⟩ = (1/√3)|001⟩ + √(2/3) * ((|01⟩+|10⟩)/√2 ⊗ |0⟩)`. -/
theorem w3_exact_stab_rank_le_two : StabilizerDecompQubit 3 W3State 2 := by
  refine ⟨![(1 / Real.sqrt 3 : ℂ), (Real.sqrt (2 / 3) : ℂ)], ![ket001, bell01_tensor_0], ?_, ?_⟩
  · intro i; fin_cases i
    · exact ket001_isQubitStabilizer
    · exact bell01_tensor_0_isQubitStabilizer
  · rw [Fin.sum_univ_two]
    funext x
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx]
    have hcoeff_real : Real.sqrt (2 / 3) * (1 / Real.sqrt 2) = 1 / Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num)]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hs2, hs3]
    have hcoeff : (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 3 : ℂ)⁻¹ := by
      have hc : (Real.sqrt (2 / 3) : ℂ) * (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 3 : ℂ)) := by
        exact_mod_cast hcoeff_real
      simpa [one_div] using hc
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    have h_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases h_cases (x 0) with hx0 | hx0 <;>
      rcases h_cases (x 1) with hx1 | hx1 <;>
      rcases h_cases (x 2) with hx2 | hx2 <;>
      simp [W3State, ket001, bell01_tensor_0, hx0, hx1, hx2, h01, h10,
        funext_iff, Fin.forall_fin_succ] <;>
      field_simp [hs2, hs3]

private lemma gauss_pow_mod5 (n : ℕ) (hn : n ≠ 0) :
    ∃ a b : ℤ, ((3 + 4 * Complex.I : ℂ) ^ n) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 5 = 3 ∧ b % 5 = 4 := by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact ⟨3, 4, by simp, by norm_num, by norm_num⟩
    · rcases ih hk with ⟨a, b, hab, ha, hb⟩
      refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
      rw [pow_succ, hab]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring

/-- **`[T1]` Non-Root-of-Unity Witness for `|W_3⟩`**:
For every `n ≥ 1`, `((3 + 4i)/5)^n ≠ 1`. -/
theorem w3_non_root_of_unity (n : ℕ) (hn : n ≠ 0) :
    (((3 + 4 * Complex.I) / 5 : ℂ) ^ n) ≠ 1 := by
  intro h
  have h5 : (5 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (3 + 4 * Complex.I : ℂ) ^ n = (5 : ℂ) ^ n := by
    rw [div_pow] at h
    exact (div_eq_one_iff_eq h5).mp h
  rcases gauss_pow_mod5 n hn with ⟨a, b, hab, _, hb⟩
  rw [hab] at hpow
  have him := congrArg Complex.im hpow
  have h5im : ((5 : ℂ) ^ n).im = 0 := by
    norm_cast
  simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, Complex.intCast_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, h5im] at him
  have hb0 : b = 0 := by exact_mod_cast him
  omega

/-! ## Part 4: Four Qutrit Magic Orbits & `|S_3⟩^{\otimes 2}` Non-Multiplicativity -/

/-- Strange state `|S_3⟩ = (|1⟩ - |2⟩)/√2`. -/
noncomputable def S3State : (Fin 1 → ZMod 3) → ℂ := fun x =>
  if x 0 = 1 then (1 / Real.sqrt 2 : ℂ)
  else if x 0 = 2 then (-1 / Real.sqrt 2 : ℂ)
  else 0

/-- Norrell state `|N_3⟩ = (-|0⟩ + 2|1⟩ - |2⟩)/√6`. -/
noncomputable def N3State : (Fin 1 → ZMod 3) → ℂ := fun x =>
  if x 0 = 0 then (-1 / Real.sqrt 6 : ℂ)
  else if x 0 = 1 then (2 / Real.sqrt 6 : ℂ)
  else (-1 / Real.sqrt 6 : ℂ)

/-- Hadamard `+1`-eigenstate `|H_3⟩ = ((1+√3)|0⟩ + |1⟩ + |2⟩)/√(6 + 2√3)`. -/
noncomputable def H3State : (Fin 1 → ZMod 3) → ℂ := fun x =>
  if x 0 = 0 then ((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)
  else (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)

/-- Qutrit `T` state `|T_3⟩ = (|0⟩ + ξ|1⟩ + ξ^*|2⟩)/√3` (`ξ = exp(2πi/9)`). -/
noncomputable def T3State : (Fin 1 → ZMod 3) → ℂ := fun x =>
  if x 0 = 0 then (1 / Real.sqrt 3 : ℂ)
  else if x 0 = 1 then xi9 * (1 / Real.sqrt 3 : ℂ)
  else (starRingEnd ℂ xi9) * (1 / Real.sqrt 3 : ℂ)

/-- Single-qutrit Fourier gate `F_3`. -/
noncomputable def fourier3 (ψ : (Fin 1 → ZMod 3) → ℂ) : (Fin 1 → ZMod 3) → ℂ := fun y =>
  (1 / Real.sqrt 3 : ℂ) * ∑ x : Fin 1 → ZMod 3, omega3 ^ ((y 0).val * (x 0).val) * ψ x

/-- Explicit check of the `|S_3⟩` trap: `F_3 |S_3⟩ = i |S_3⟩` (amplitude at `|0⟩` stays zero). -/
theorem fourier3_S3_eq : fourier3 S3State = Complex.I • S3State := by
  funext y
  rw [fourier3, sum_fin1_zmod3]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hi_sqrt : omega3 - omega3 ^ 2 = Complex.I * Real.sqrt 3 := by
    apply Complex.ext
    · simp only [Complex.sub_re, pow_two, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, omega3_re, omega3_im]
      nlinarith [hs]
    · simp only [Complex.sub_im, pow_two, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, omega3_re, omega3_im]
      ring
  have hs6 : (1 / (Real.sqrt 3 : ℂ)) * ((1 / (Real.sqrt 2 : ℂ)) * (Complex.I * Real.sqrt 3)) =
      Complex.I * (1 / Real.sqrt 2 : ℂ) := by
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    field_simp [hs3]
  have hy_eq : y = ![y 0] := by ext i; fin_cases i; rfl
  rw [hy_eq]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hval0 : ((0 : ZMod 3).val : ℕ) = 0 := by decide
  have hval1 : ((1 : ZMod 3).val : ℕ) = 1 := by decide
  have hval2 : ((2 : ZMod 3).val : ℕ) = 2 := by decide
  have hy_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases hy_cases (y 0) with hy0 | hy0 | hy0 <;> rw [hy0]
  · simp only [S3State, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      h01, h02, h21, ↓reduceIte, hval0, zero_mul, pow_zero, one_mul, mul_zero, zero_add]
    ring
  · simp only [S3State, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      h01, h02, h21, ↓reduceIte, hval0, hval1, hval2, pow_zero, mul_zero, zero_add,
      one_mul, pow_one]
    have hneg : (1 / Real.sqrt 3 : ℂ) * (omega3 * (1 / Real.sqrt 2 : ℂ) +
        omega3 ^ 2 * (-1 / Real.sqrt 2 : ℂ)) =
        (1 / Real.sqrt 3 : ℂ) * ((1 / Real.sqrt 2 : ℂ) * (omega3 - omega3 ^ 2)) := by ring
    rw [hneg, hi_sqrt, hs6]
  · simp only [S3State, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      h01, h02, h12.symm, ↓reduceIte, hval0, hval1, hval2, pow_zero, mul_zero,
      zero_add, mul_one]
    have h4 : omega3 ^ (2 * 2) = omega3 := by
      rw [show (2 * 2 : ℕ) = 4 by norm_num, omega3_pow_mod]
      norm_num
    have hneg : (1 / Real.sqrt 3 : ℂ) * (omega3 ^ 2 * (1 / Real.sqrt 2 : ℂ) +
        omega3 ^ (2 * 2) * (-1 / Real.sqrt 2 : ℂ)) =
        -(1 / Real.sqrt 3 : ℂ) * ((1 / Real.sqrt 2 : ℂ) * (omega3 - omega3 ^ 2)) := by
      rw [h4]; ring
    rw [hneg, hi_sqrt]
    field_simp [hs3]

/-- Two-copy tensor state `|S_3⟩^{\otimes 2}` on `Fin 2 → ZMod 3`. -/
noncomputable def S3SqState : (Fin 2 → ZMod 3) → ℂ := fun x =>
  S3State (fun _ => x 0) * S3State (fun _ => x 1)

/-- Diagonal quadratic 2-qutrit stabilizer state `(|00⟩ + ω^2|11⟩ + ω^2|22⟩)/√3`. -/
noncomputable def stab2_diag : (Fin 2 → ZMod 3) → ℂ := fun x =>
  if x 0 = x 1 then (1 / Real.sqrt 3 : ℂ) * omega3 ^ (2 * (x 0).val ^ 2) else 0

/-- Anti-diagonal quadratic 2-qutrit stabilizer state `(|00⟩ + ω^2|12⟩ + ω^2|21⟩)/√3`. -/
noncomputable def stab2_anti : (Fin 2 → ZMod 3) → ℂ := fun x =>
  if x 1 = -x 0 then (1 / Real.sqrt 3 : ℂ) * omega3 ^ (2 * (x 0).val ^ 2) else 0

lemma stab2_diag_isQutritStabilizer : IsQutritStabilizer 2 stab2_diag := by
  let M : (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) := {
    toFun := fun c => ![c 0, c 0]
    map_add' := fun a b => by ext i; fin_cases i <;> simp
    map_smul' := fun r a => by ext i; fin_cases i <;> simp
  }
  have hM : Function.Injective M := by
    intro a b hab; ext i; fin_cases i; exact congrFun hab 0
  refine ⟨{
    k := 1
    hk := by omega
    M := M
    hM := hM
    shift := 0
    u := 1
    hu := by simp
    lin := 0
    quad := fun _ _ => 2
  }, ?_⟩
  funext x
  have hiff : (∃ c : Fin 1 → ZMod 3, x = 0 + M c) ↔ x 0 = x 1 := by
    constructor
    · rintro ⟨c, rfl⟩; simp [M]
    · intro h; exact ⟨fun _ => x 0, by ext i; fin_cases i <;> simp [M, h]⟩
  by_cases hx : x 0 = x 1
  · have hex : ∃ c : Fin 1 → ZMod 3, x = 0 + M c := hiff.mpr hx
    have hc0 : Classical.choose hex 0 = x 0 := by
      have hspec := congrFun (Classical.choose_spec hex) 0
      rw [Pi.add_apply, Pi.zero_apply, zero_add] at hspec
      change x 0 = Classical.choose hex 0 at hspec
      exact hspec.symm
    simp only [stab2_diag, if_pos hx, QutritStabParam.toVec]
    rw [dif_pos hex]
    simp only [pow_one, one_mul, Pi.zero_apply, ZMod.val_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [hc0]
    have h2 : ((2 : ZMod 3).val : ℕ) = 2 := by decide
    rw [h2, pow_two]; ring_nf
  · have hne : ¬∃ c : Fin 1 → ZMod 3, x = 0 + M c := fun h => hx (hiff.mp h)
    simp only [stab2_diag, if_neg hx, QutritStabParam.toVec, dif_neg hne]

lemma stab2_anti_isQutritStabilizer : IsQutritStabilizer 2 stab2_anti := by
  let M : (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) := {
    toFun := fun c => ![c 0, -c 0]
    map_add' := fun a b => by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun r a => by ext i; fin_cases i <;> simp
  }
  have hM : Function.Injective M := by
    intro a b hab; ext i; fin_cases i; exact congrFun hab 0
  refine ⟨{
    k := 1
    hk := by omega
    M := M
    hM := hM
    shift := 0
    u := 1
    hu := by simp
    lin := 0
    quad := fun _ _ => 2
  }, ?_⟩
  funext x
  have hiff : (∃ c : Fin 1 → ZMod 3, x = 0 + M c) ↔ x 1 = -x 0 := by
    constructor
    · rintro ⟨c, rfl⟩; simp [M]
    · intro h; exact ⟨fun _ => x 0, by ext i; fin_cases i <;> simp [M, h]⟩
  by_cases hx : x 1 = -x 0
  · have hex : ∃ c : Fin 1 → ZMod 3, x = 0 + M c := hiff.mpr hx
    have hc0 : Classical.choose hex 0 = x 0 := by
      have hspec := congrFun (Classical.choose_spec hex) 0
      rw [Pi.add_apply, Pi.zero_apply, zero_add] at hspec
      change x 0 = Classical.choose hex 0 at hspec
      exact hspec.symm
    simp only [stab2_anti, if_pos hx, QutritStabParam.toVec]
    rw [dif_pos hex]
    simp only [pow_one, one_mul, Pi.zero_apply, ZMod.val_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [hc0]
    have h2 : ((2 : ZMod 3).val : ℕ) = 2 := by decide
    rw [h2, pow_two]; ring_nf
  · have hne : ¬∃ c : Fin 1 → ZMod 3, x = 0 + M c := fun h => hx (hiff.mp h)
    simp only [stab2_anti, if_neg hx, QutritStabParam.toVec, dif_neg hne]

private lemma s3_sq_decomp_identity :
    S3SqState = ∑ i : Fin 2,
      (![((Real.sqrt 3 / 2 : ℂ) * omega3), -((Real.sqrt 3 / 2 : ℂ) * omega3)] i) •
      (![stab2_diag, stab2_anti] i) := by
  rw [Fin.sum_univ_two]
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  have h3 : (Real.sqrt 3 / 2 : ℂ) * omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ 2) = (1 / 2 : ℂ) := by
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    have hcub : omega3 * omega3 ^ 2 = 1 := by rw [← pow_succ', omega3_cubed]
    calc
      (Real.sqrt 3 / 2 : ℂ) * omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ 2)
          = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹) * (omega3 * omega3 ^ 2) * (1 / 2 : ℂ) := by ring
      _ = 1 * 1 * (1 / 2 : ℂ) := by rw [mul_inv_cancel₀ hs3, hcub]
      _ = (1 / 2 : ℂ) := by ring
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    simpa [one_div] using inv_sqrt_mul_inv_sqrt 2 (by norm_num)
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hn0 : -(0 : ZMod 3) = 0 := by decide
  have hn1 : -(1 : ZMod 3) = 2 := by decide
  have hn2 : -(2 : ZMod 3) = 1 := by decide
  have hv0 : ((0 : ZMod 3).val : ℕ) = 0 := by decide
  have hv1 : ((1 : ZMod 3).val : ℕ) = 1 := by decide
  have hv2 : ((2 : ZMod 3).val : ℕ) = 2 := by decide
  have h8 : omega3 ^ 8 = omega3 ^ 2 := by rw [omega3_pow_mod]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hx_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases hx_cases (x 0) with hx0 | hx0 | hx0 <;>
    rcases hx_cases (x 1) with hx1 | hx1 | hx1
  all_goals rw [hx0, hx1]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h01, h02, hn0, hv0]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h01, h02, h01.symm, hn0]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h01, h02, h02.symm, hn0]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h01, h02, h01.symm, hn1]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, hn1, h12, hv1]
    rw [hs2, ← h3]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h12, h12.symm, hn1, hv1]
    rw [show (Real.sqrt 2 : ℂ)⁻¹ * (-1 / (Real.sqrt 2 : ℂ)) = -(1 / 2 : ℂ) by
      calc
        _ = -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = -(1 / 2 : ℂ) := by rw [hs2]]
    rw [← h3]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h01, h02, h02.symm, hn2, h12.symm]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, h12.symm, hn2, hv2]
    rw [h8, show (-1 / (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ)⁻¹ = -(1 / 2 : ℂ) by
      calc
        _ = -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = -(1 / 2 : ℂ) := by rw [hs2]]
    rw [← h3]
  · simp [S3SqState, S3State, stab2_diag, stab2_anti, hn2, h12.symm, hv2]
    rw [h8, show (-1 / (Real.sqrt 2 : ℂ)) * (-1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) by
      calc
        _ = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = (1 / 2 : ℂ) := hs2]
    rw [← h3]

/-- **`[T1]` Exact 2-Term Decomposition of `|S_3⟩^{\otimes 2}`**
(explicitly crediting Labib–Russo, `arXiv:2605.28586`):
`((√3/2)ω) |stab2_diag⟩ - ((√3/2)ω) |stab2_anti⟩ = |S_3⟩^{\otimes 2}`. -/
theorem s3_sq_exact_stab_rank_le_two : StabilizerDecompQutrit 2 S3SqState 2 := by
  refine ⟨![((Real.sqrt 3 / 2 : ℂ) * omega3), -((Real.sqrt 3 / 2 : ℂ) * omega3)],
    ![stab2_diag, stab2_anti], ?_, s3_sq_decomp_identity⟩
  intro i; fin_cases i
  · exact stab2_diag_isQutritStabilizer
  · exact stab2_anti_isQutritStabilizer

/-- Upper bound `‖(√3/2)ω‖ + ‖-(√3/2)ω‖ = √3`, giving `ξ(|S_3⟩^{\otimes 2}) ≤ 3`. -/
theorem s3_sq_extent_le_three :
    ∃ (c : Fin 2 → ℂ) (σ : Fin 2 → (Fin 2 → ZMod 3) → ℂ),
      (∀ i, IsQutritStabilizer 2 (σ i)) ∧
      S3SqState = ∑ i, c i • σ i ∧
      (∑ i : Fin 2, ‖c i‖) ^ 2 = 3 := by
  let c : Fin 2 → ℂ := ![((Real.sqrt 3 / 2 : ℂ) * omega3), -((Real.sqrt 3 / 2 : ℂ) * omega3)]
  let σ : Fin 2 → (Fin 2 → ZMod 3) → ℂ := ![stab2_diag, stab2_anti]
  have hstab : ∀ i, IsQutritStabilizer 2 (σ i) := fun i => by
    fin_cases i
    · exact stab2_diag_isQutritStabilizer
    · exact stab2_anti_isQutritStabilizer
  have hnorm_c : ‖((Real.sqrt 3 / 2 : ℂ) * omega3)‖ = Real.sqrt 3 / 2 := by
    rw [norm_mul, norm_omega3, mul_one]
    have hp : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
    simp
  have hext : (∑ i : Fin 2, ‖c i‖) ^ 2 = 3 := by
    rw [Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, hnorm_c]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hs]
  exact ⟨c, σ, hstab, s3_sq_decomp_identity, hext⟩

private lemma innerQutrit1_conj_symm (φ ψ : (Fin 1 → ZMod 3) → ℂ) :
    innerQutrit1 φ ψ = starRingEnd ℂ (innerQutrit1 ψ φ) := by
  simp only [innerQutrit1, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

private lemma innerQutrit1_sum_right {R : ℕ} (φ : (Fin 1 → ZMod 3) → ℂ)
    (c : Fin R → ℂ) (σ : Fin R → (Fin 1 → ZMod 3) → ℂ) :
    innerQutrit1 φ (∑ i, c i • σ i) = ∑ i, c i * innerQutrit1 φ (σ i) := by
  simp only [innerQutrit1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma omega3_pow_sub_normSq (m n : ℕ) :
    Complex.normSq (omega3 ^ m - omega3 ^ n) ≤ 3 := by
  rw [omega3_pow_mod m, omega3_pow_mod n]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1w : Complex.normSq (1 - omega3) = 3 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      omega3_re, omega3_im]
    nlinarith [hs]
  have h1w2 : Complex.normSq (1 - omega3 ^ 2) = 3 := by
    rw [show omega3 ^ 2 = -1 - omega3 by linear_combination omega3_sq_add_omega3_add_one]
    have hrew : (1 : ℂ) - (-1 - omega3) = 2 + omega3 := by ring
    rw [hrew, Complex.normSq_apply, Complex.add_re, Complex.add_im, omega3_re, omega3_im]
    norm_num
    nlinarith [hs]
  have hww2 : Complex.normSq (omega3 - omega3 ^ 2) = 3 := by
    have heq : omega3 - omega3 ^ 2 = omega3 * (1 - omega3) := by ring
    rw [heq, Complex.normSq_mul, normSq_omega3, one_mul, h1w]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;> rw [hm, hn]
  · simp
  · simpa using h1w.le
  · simpa using h1w2.le
  · rw [← Complex.normSq_neg, neg_sub]; simpa using h1w.le
  · simp
  · simpa using hww2.le
  · rw [← Complex.normSq_neg, neg_sub]; simpa using h1w2.le
  · rw [← Complex.normSq_neg, neg_sub]; simpa using hww2.le
  · simp

/-- Exact dual stabilizer-fidelity bound for `|S_3⟩`:
`max_{σ ∈ Stab₁(3)} |⟨σ | S_3⟩|^2 ≤ 1/2`. -/
theorem s3_max_stab_overlap_le_half (σ : (Fin 1 → ZMod 3) → ℂ) (hσ : IsQutritStabilizer 1 σ) :
    ‖innerQutrit1 σ S3State‖ ^ 2 ≤ 1 / 2 := by
  rcases qutrit_single_stab_form hσ with ⟨v, u, hu, hvec⟩ | ⟨u, a, b, hu, hvec⟩
  · rw [innerQutrit1, sum_fin1_zmod3]
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hs2 : ‖(1 / Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, one_div, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hn2 : ‖(-1 / Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [show (-1 / Real.sqrt 2 : ℂ) = -(1 / Real.sqrt 2 : ℂ) by ring, norm_neg]; exact hs2
    have hS0 : S3State ![0] = 0 := by simp [S3State, h01, h02]
    have hS1 : S3State ![1] = (1 / Real.sqrt 2 : ℂ) := by simp [S3State]
    have hS2 : S3State ![2] = (-1 / Real.sqrt 2 : ℂ) := by simp [S3State, h21]
    have hv_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hv_cases v with rfl | rfl | rfl
    · have s0 : σ ![0] = u := by rw [hvec]; simp
      have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
      have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
      rw [s0, s1, s2, hS0, hS1, hS2]
      simp only [mul_zero, map_zero, zero_mul, add_zero, norm_zero]
      norm_num
    · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
      have s1 : σ ![1] = u := by rw [hvec]; simp
      have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
      rw [s0, s1, s2, hS0, hS1, hS2]
      simp only [map_zero, zero_mul, zero_add, add_zero, norm_mul, Complex.norm_conj, hu,
        one_mul, hs2]
      norm_num
    · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
      have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
      have s2 : σ ![2] = u := by rw [hvec]; simp
      rw [s0, s1, s2, hS0, hS1, hS2]
      simp only [map_zero, zero_mul, zero_add, norm_mul, Complex.norm_conj, hu, one_mul, hn2]
      norm_num
  · rw [innerQutrit1, sum_fin1_zmod3]
    simp only [hvec, S3State, Matrix.cons_val_zero, ZMod.val_zero, ZMod.val_one]
    have h2v : ((2 : ZMod 3).val : ℕ) = 2 := by decide
    have hzero : (0 : ZMod 3) ≠ 1 := by decide
    have hzero2 : (0 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [hzero, hzero2, h21, ↓reduceIte, mul_zero, zero_add, mul_one,
      one_pow, h2v, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have hfactor :
        starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) * (1 / Real.sqrt 2 : ℂ) +
        starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val * 2 + b.val * 4)) * (-1 / Real.sqrt 2 : ℂ) =
        (starRingEnd ℂ u) * ((1 / Real.sqrt 6 : ℂ)) *
          (omega3 ^ (2 * (a.val + b.val)) - omega3 ^ (2 * (a.val * 2 + b.val * 4))) := by
      have hs6 : (1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / Real.sqrt 6 : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul,
          one_div_mul_one_div, ← Real.sqrt_mul (by norm_num)]
        norm_num
      have hc3 : starRingEnd ℂ (1 / Real.sqrt 3 : ℂ) = (1 / Real.sqrt 3 : ℂ) := by
        simp [Complex.conj_ofReal]
      have hcw (k : ℕ) : starRingEnd ℂ (omega3 ^ k) = omega3 ^ (2 * k) := by
        rw [map_pow, star_omega3, ← pow_mul]
      simp only [map_mul, hc3, hcw]
      calc
        starRingEnd ℂ u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (2 * (a.val + b.val)) * (1 / Real.sqrt 2 : ℂ) +
            starRingEnd ℂ u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (2 * (a.val * 2 + b.val * 4)) *
              (-1 / Real.sqrt 2 : ℂ)
            = starRingEnd ℂ u * ((1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 2 : ℂ)) *
                (omega3 ^ (2 * (a.val + b.val)) - omega3 ^ (2 * (a.val * 2 + b.val * 4))) := by ring
        _ = starRingEnd ℂ u * (1 / Real.sqrt 6 : ℂ) *
              (omega3 ^ (2 * (a.val + b.val)) - omega3 ^ (2 * (a.val * 2 + b.val * 4))) := by
          rw [hs6]
    rw [hfactor, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_conj, Complex.normSq_eq_norm_sq u, hu, one_pow, one_mul]
    have hs6_sq : Complex.normSq (1 / Real.sqrt 6 : ℂ) = 1 / 6 := by
      rw [Complex.normSq_eq_norm_sq]
      simp [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [hs6_sq]
    linarith [omega3_pow_sub_normSq (2 * (a.val + b.val)) (2 * (a.val * 2 + b.val * 4))]

lemma S3_norm_sq : innerQutrit1 S3State S3State = 1 := by
  rw [innerQutrit1, sum_fin1_zmod3]
  have h01 : ¬((0 : ZMod 3) = 1) := by decide
  have h02 : ¬((0 : ZMod 3) = 2) := by decide
  have h21 : ¬((2 : ZMod 3) = 1) := by decide
  have h1 : S3State ![0] = 0 := by simp [S3State, h01, h02]
  have h2 : S3State ![1] = (1 / Real.sqrt 2 : ℂ) := by simp [S3State]
  have h3 : S3State ![2] = (-1 / Real.sqrt 2 : ℂ) := by simp [S3State, h21]
  rw [h1, h2, h3]
  simp only [map_zero, zero_mul, zero_add]
  have hc2 : starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) = (1 / Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hcn2 : starRingEnd ℂ (-1 / Real.sqrt 2 : ℂ) = (-1 / Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hc2, hcn2]
  have hs2 := inv_sqrt_mul_inv_sqrt 2 (by norm_num)
  calc
    (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) + (-1 / Real.sqrt 2 : ℂ) * (-1 / Real.sqrt 2 : ℂ)
        = 2 * ((1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ)) := by ring
    _ = 2 * (1 / 2 : ℂ) := by rw [hs2]; norm_num
    _ = 1 := by norm_num

/-- **`[T1]` Dual Extent Lower Bound `ξ(|S_3⟩) ≥ 2`**:
Every exact single-qutrit stabilizer decomposition `|S_3⟩ = ∑ c_i |σ_i⟩` obeys `(∑ ‖c_i‖)^2 ≥ 2`. -/
theorem s3_extent_ge_two {R : ℕ} (c : Fin R → ℂ) (σ : Fin R → (Fin 1 → ZMod 3) → ℂ)
    (hσ : ∀ i, IsQutritStabilizer 1 (σ i)) (hdecomp : S3State = ∑ i, c i • σ i) :
    (2 : ℝ) ≤ (∑ i, ‖c i‖) ^ 2 := by
  have hid : (1 : ℂ) = ∑ i, c i * innerQutrit1 S3State (σ i) := by
    calc
      (1 : ℂ) = innerQutrit1 S3State S3State := S3_norm_sq.symm
      _ = innerQutrit1 S3State (∑ i, c i • σ i) := by rw [← hdecomp]
      _ = ∑ i, c i * innerQutrit1 S3State (σ i) := innerQutrit1_sum_right S3State c σ
  have hnorm1 : (1 : ℝ) ≤ ∑ i, ‖c i * innerQutrit1 S3State (σ i)‖ := by
    simpa [← hid] using norm_sum_le Finset.univ fun i => c i * innerQutrit1 S3State (σ i)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hterm : ∀ i, ‖c i * innerQutrit1 S3State (σ i)‖ ≤ ‖c i‖ * (1 / Real.sqrt 2) := by
    intro i
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hov : ‖innerQutrit1 S3State (σ i)‖ = ‖innerQutrit1 (σ i) S3State‖ := by
      rw [innerQutrit1_conj_symm, Complex.norm_conj]
    rw [hov]
    have hsq : ‖innerQutrit1 (σ i) S3State‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      calc
        ‖innerQutrit1 (σ i) S3State‖ ^ 2 ≤ 1 / 2 := s3_max_stab_overlap_le_half (σ i) (hσ i)
        _ = (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hsum_le : (1 : ℝ) ≤ (∑ i, ‖c i‖) * (1 / Real.sqrt 2) := by
    calc
      (1 : ℝ) ≤ ∑ i, ‖c i * innerQutrit1 S3State (σ i)‖ := hnorm1
      _ ≤ ∑ i, ‖c i‖ * (1 / Real.sqrt 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, ‖c i‖) * (1 / Real.sqrt 2) := by rw [← Finset.sum_mul]
  have hr2 : Real.sqrt 2 ≤ ∑ i, ‖c i‖ := by
    have hm := mul_le_mul_of_nonneg_right hsum_le hs2_pos.le
    rw [one_mul, mul_assoc, one_div, inv_mul_cancel₀ hs2_pos.ne', mul_one] at hm
    exact hm
  have hsq2 : (Real.sqrt 2) ^ 2 ≤ (∑ i, ‖c i‖) ^ 2 :=
    pow_le_pow_left₀ hs2_pos.le hr2 2
  rwa [Real.sq_sqrt (by norm_num)] at hsq2

/-- **`[T1]` Strict Non-Multiplicativity of Qutrit Stabilizer Extent**:
`ξ(|S_3⟩^{\otimes 2}) ≤ 3 < 4 ≤ ξ(|S_3⟩)^2`. -/
theorem s3_extent_strict_non_multiplicative :
    (∃ (c₂ : Fin 2 → ℂ) (σ₂ : Fin 2 → (Fin 2 → ZMod 3) → ℂ),
      (∀ i, IsQutritStabilizer 2 (σ₂ i)) ∧
      S3SqState = ∑ i, c₂ i • σ₂ i ∧
      (∑ i, ‖c₂ i‖) ^ 2 = 3) ∧
    (∀ {R₁ R₂ : ℕ} (d₁ : Fin R₁ → ℂ) (τ₁ : Fin R₁ → (Fin 1 → ZMod 3) → ℂ)
      (d₂ : Fin R₂ → ℂ) (τ₂ : Fin R₂ → (Fin 1 → ZMod 3) → ℂ),
      (∀ i, IsQutritStabilizer 1 (τ₁ i)) → (∀ j, IsQutritStabilizer 1 (τ₂ j)) →
      S3State = ∑ i, d₁ i • τ₁ i → S3State = ∑ j, d₂ j • τ₂ j →
      (3 : ℝ) < (∑ i, ‖d₁ i‖) ^ 2 * (∑ j, ‖d₂ j‖) ^ 2) := by
  refine ⟨s3_sq_extent_le_three, fun d₁ τ₁ d₂ τ₂ h1 h2 hd1 hd2 => ?_⟩
  have hge1 := s3_extent_ge_two d₁ τ₁ h1 hd1
  have hge2 := s3_extent_ge_two d₂ τ₂ h2 hd2
  nlinarith

private lemma not_stab_of_max_overlap_lt_one (ψ : (Fin 1 → ZMod 3) → ℂ)
    (hnorm : innerQutrit1 ψ ψ = 1)
    (hlt : ∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ ψ‖ ^ 2 < 1) :
    ¬ IsQutritStabilizer 1 ψ := by
  intro h
  have := hlt ψ h
  rw [hnorm] at this
  norm_num at this

/-- **`[T1]` Strange State `|S_3⟩` Non-Stabilizer Theorem**. -/
theorem s3_not_stabilizer :
    (∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ S3State‖ ^ 2 < 1) ∧
    ¬ IsQutritStabilizer 1 S3State := by
  have hlt : ∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ S3State‖ ^ 2 < 1 := fun σ hσ =>
    lt_of_le_of_lt (s3_max_stab_overlap_le_half σ hσ) (by norm_num)
  exact ⟨hlt, not_stab_of_max_overlap_lt_one S3State S3_norm_sq hlt⟩

lemma N3_norm_sq : innerQutrit1 N3State N3State = 1 := by
  rw [innerQutrit1, sum_fin1_zmod3]
  have h01 : ¬((1 : ZMod 3) = 0) := by decide
  have h20 : ¬((2 : ZMod 3) = 0) := by decide
  have h21 : ¬((2 : ZMod 3) = 1) := by decide
  have h0 : N3State ![0] = (-1 / Real.sqrt 6 : ℂ) := by simp [N3State]
  have h1 : N3State ![1] = (2 / Real.sqrt 6 : ℂ) := by simp [N3State, h01]
  have h2 : N3State ![2] = (-1 / Real.sqrt 6 : ℂ) := by simp [N3State, h20, h21]
  rw [h0, h1, h2]
  have hcn1 : starRingEnd ℂ (-1 / Real.sqrt 6 : ℂ) = (-1 / Real.sqrt 6 : ℂ) := by
    rw [show (-1 / Real.sqrt 6 : ℂ) = ((-1 / Real.sqrt 6 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have hc2 : starRingEnd ℂ (2 / Real.sqrt 6 : ℂ) = (2 / Real.sqrt 6 : ℂ) := by
    rw [show (2 / Real.sqrt 6 : ℂ) = ((2 / Real.sqrt 6 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [hcn1, hc2]
  have hs6 := inv_sqrt_mul_inv_sqrt 6 (by norm_num)
  calc
    (-1 / Real.sqrt 6 : ℂ) * (-1 / Real.sqrt 6 : ℂ) + (2 / Real.sqrt 6 : ℂ) * (2 / Real.sqrt 6 : ℂ) +
        (-1 / Real.sqrt 6 : ℂ) * (-1 / Real.sqrt 6 : ℂ)
        = 6 * ((1 / Real.sqrt 6 : ℂ) * (1 / Real.sqrt 6 : ℂ)) := by ring
    _ = 6 * (1 / 6 : ℂ) := by rw [hs6]; norm_num
    _ = 1 := by norm_num

/-- **`[T1]` Norrell State `|N_3⟩` Non-Stabilizer Theorem**. -/
theorem n3_not_stabilizer :
    (∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ N3State‖ ^ 2 < 1) ∧
    ¬ IsQutritStabilizer 1 N3State := by
  have hlt : ∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ N3State‖ ^ 2 < 1 := by
    intro σ hσ
    rcases qutrit_single_stab_form hσ with ⟨v, u, hu, hvec⟩ | ⟨u, a, b, hu, hvec⟩
    · rw [innerQutrit1, sum_fin1_zmod3]
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      have hN0 : N3State ![0] = (-1 / Real.sqrt 6 : ℂ) := by simp [N3State]
      have hN1 : N3State ![1] = (2 / Real.sqrt 6 : ℂ) := by simp [N3State, h01.symm]
      have hN2 : N3State ![2] = (-1 / Real.sqrt 6 : ℂ) := by simp [N3State, h20, h21]
      have hs6_1 : ‖(-1 / Real.sqrt 6 : ℂ)‖ ^ 2 = 1 / 6 := by
        rw [show (-1 / Real.sqrt 6 : ℂ) = ((-1 / Real.sqrt 6 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_div, neg_sq, div_pow, one_pow,
          Real.sq_sqrt (by norm_num)]
      have hs6_2 : ‖(2 / Real.sqrt 6 : ℂ)‖ ^ 2 = 4 / 6 := by
        rw [show (2 / Real.sqrt 6 : ℂ) = ((2 / Real.sqrt 6 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
          Real.sq_sqrt (by norm_num)]; norm_num
      have hv_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hv_cases v with rfl | rfl | rfl
      · have s0 : σ ![0] = u := by rw [hvec]; simp
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hN0, hN1, hN2]
        simp only [map_zero, zero_mul, add_zero, norm_mul, Complex.norm_conj, hu, one_mul, hs6_1]
        norm_num
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = u := by rw [hvec]; simp
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hN0, hN1, hN2]
        simp only [map_zero, zero_mul, zero_add, add_zero, norm_mul, Complex.norm_conj, hu,
          one_mul, hs6_2]
        norm_num
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = u := by rw [hvec]; simp
        rw [s0, s1, s2, hN0, hN1, hN2]
        simp only [map_zero, zero_mul, zero_add, norm_mul, Complex.norm_conj, hu, one_mul, hs6_1]
        norm_num
    · rw [innerQutrit1, sum_fin1_zmod3]
      simp only [hvec, N3State, Matrix.cons_val_zero, ZMod.val_zero, ZMod.val_one]
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp only [h01.symm, h20, h21, ↓reduceIte, mul_zero, add_zero,
        zero_pow (by norm_num : 2 ≠ 0), one_pow, pow_zero, mul_one]
      have h1 : ∀ k : ℕ, ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ k)‖ = 1 / Real.sqrt 3 := by
        intro k
        rw [Complex.norm_conj, norm_mul, norm_mul, hu, one_mul, norm_pow, norm_omega3, one_pow,
          mul_one]
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1' : ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ))‖ = 1 / Real.sqrt 3 := by
        simpa using h1 0
      have hn1 : ‖(-1 / Real.sqrt 6 : ℂ)‖ = 1 / Real.sqrt 6 := by
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hn2 : ‖(2 / Real.sqrt 6 : ℂ)‖ = 2 / Real.sqrt 6 := by
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have htri : ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ)) * (-1 / Real.sqrt 6 : ℂ) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) * (2 / Real.sqrt 6 : ℂ) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) *
            omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
            (-1 / Real.sqrt 6 : ℂ)‖ ≤
          4 / (Real.sqrt 3 * Real.sqrt 6) := by
        calc
          _ ≤ ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ)) * (-1 / Real.sqrt 6 : ℂ)‖ +
              ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) * (2 / Real.sqrt 6 : ℂ)‖ +
              ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) *
                omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
                (-1 / Real.sqrt 6 : ℂ)‖ := norm_add₃_le
          _ = (1 / Real.sqrt 3) * (1 / Real.sqrt 6) + (1 / Real.sqrt 3) * (2 / Real.sqrt 6) +
              (1 / Real.sqrt 3) * (1 / Real.sqrt 6) := by
            simp only [norm_mul, h1', h1, hn1, hn2]
          _ = 4 / (Real.sqrt 3 * Real.sqrt 6) := by ring
      have hsq_le : ‖_‖ ^ 2 ≤ (4 / (Real.sqrt 3 * Real.sqrt 6)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hval : (4 / (Real.sqrt 3 * Real.sqrt 6)) ^ 2 = 16 / 18 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
  exact ⟨hlt, not_stab_of_max_overlap_lt_one N3State N3_norm_sq hlt⟩

lemma H3_norm_sq : innerQutrit1 H3State H3State = 1 := by
  rw [innerQutrit1, sum_fin1_zmod3]
  have h01 : (1 : ZMod 3) ≠ 0 := by decide
  have h02 : (2 : ZMod 3) ≠ 0 := by decide
  simp only [H3State, Matrix.cons_val_zero, ↓reduceIte, h01, h02]
  have hc0 : starRingEnd ℂ (((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) =
      (((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hc1 : starRingEnd ℂ ((1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) =
      ((1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [show ((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) =
      (((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) by push_cast; rfl]
  rw [show (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) =
      ((1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) by push_cast; rfl]
  rw [hc0, hc1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd_pos : 0 < 6 + 2 * Real.sqrt 3 := by positivity
  have hd_sq : Real.sqrt (6 + 2 * Real.sqrt 3) ^ 2 = 6 + 2 * Real.sqrt 3 :=
    Real.sq_sqrt hd_pos.le
  have hd_sq' : Real.sqrt (6 + Real.sqrt 3 * 2) ^ 2 = 6 + Real.sqrt 3 * 2 := by
    rw [mul_comm]; exact hd_sq
  have hd_ne : Real.sqrt (6 + 2 * Real.sqrt 3) ≠ 0 := by positivity
  field_simp [hd_ne]
  nlinarith [hs3, hd_sq']

/-- **`[T1]` Hadamard Eigenstate `|H_3⟩` Non-Stabilizer Theorem**. -/
theorem h3_not_stabilizer :
    (∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ H3State‖ ^ 2 < 1) ∧
    ¬ IsQutritStabilizer 1 H3State := by
  have hlt : ∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ H3State‖ ^ 2 < 1 := by
    intro σ hσ
    have hs3_pos : 0 < Real.sqrt 3 := by positivity
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_lt3 : Real.sqrt 3 < 3 := by nlinarith [hs3_sq]
    have hd_pos : 0 < 6 + 2 * Real.sqrt 3 := by positivity
    have hd_sq : Real.sqrt (6 + 2 * Real.sqrt 3) ^ 2 = 6 + 2 * Real.sqrt 3 :=
      Real.sq_sqrt hd_pos.le
    rcases qutrit_single_stab_form hσ with ⟨v, u, hu, hvec⟩ | ⟨u, a, b, hu, hvec⟩
    · rw [innerQutrit1, sum_fin1_zmod3]
      have h01 : (1 : ZMod 3) ≠ 0 := by decide
      have h02 : (2 : ZMod 3) ≠ 0 := by decide
      have hH0 : H3State ![0] = ((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) := by
        simp [H3State]
      have hH1 : H3State ![1] = (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) := by
        simp [H3State, h01]
      have hH2 : H3State ![2] = (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) := by
        simp [H3State, h02]
      have hsH0 : ‖((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ ^ 2 =
          (1 + Real.sqrt 3) ^ 2 / (6 + 2 * Real.sqrt 3) := by
        rw [norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_pow, hd_sq]
      have hsH1 : ‖(1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ ^ 2 = 1 / (6 + 2 * Real.sqrt 3) := by
        rw [show (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) =
            ((1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow, hd_sq]
      have hv_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hv_cases v with rfl | rfl | rfl
      · have s0 : σ ![0] = u := by rw [hvec]; simp
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hH0, hH1, hH2]
        simp only [map_zero, zero_mul, add_zero, norm_mul, Complex.norm_conj, hu, one_mul, hsH0]
        rw [div_lt_one hd_pos]
        nlinarith [hs3_sq, hs3_lt3]
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = u := by rw [hvec]; simp
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hH0, hH1, hH2]
        simp only [map_zero, zero_mul, zero_add, add_zero, norm_mul, Complex.norm_conj, hu,
          one_mul, hsH1]
        rw [div_lt_one hd_pos]
        linarith
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = u := by rw [hvec]; simp
        rw [s0, s1, s2, hH0, hH1, hH2]
        simp only [map_zero, zero_mul, zero_add, norm_mul, Complex.norm_conj, hu, one_mul, hsH1]
        rw [div_lt_one hd_pos]
        linarith
    · rw [innerQutrit1, sum_fin1_zmod3]
      simp only [hvec, H3State, Matrix.cons_val_zero, ZMod.val_zero, ZMod.val_one]
      have h01 : (1 : ZMod 3) ≠ 0 := by decide
      have h02 : (2 : ZMod 3) ≠ 0 := by decide
      simp only [↓reduceIte, h01, h02, mul_zero, add_zero,
        zero_pow (by norm_num : 2 ≠ 0), one_pow, pow_zero, mul_one]
      let den := Real.sqrt 3 * Real.sqrt (6 + 2 * Real.sqrt 3)
      have hden_pos : 0 < den := by positivity
      have h1 : ∀ k : ℕ, ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ k)‖ = 1 / Real.sqrt 3 := by
        intro k
        rw [Complex.norm_conj, norm_mul, norm_mul, hu, one_mul, norm_pow, norm_omega3, one_pow,
          mul_one]
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1' : ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ))‖ = 1 / Real.sqrt 3 := by
        simpa using h1 0
      have ha0 : ‖((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ =
          (1 + Real.sqrt 3) / Real.sqrt (6 + 2 * Real.sqrt 3) := by
        rw [norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have ha1 : ‖(1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ =
          1 / Real.sqrt (6 + 2 * Real.sqrt 3) := by
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have htri : ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ)) *
            ((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) *
            (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) *
            omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
            (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ ≤ (3 + Real.sqrt 3) / den := by
        calc
          _ ≤ ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ)) *
                ((1 + Real.sqrt 3 : ℝ) / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ +
              ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) *
                (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ +
              ‖starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) *
                omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
                (1 / Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ)‖ := norm_add₃_le
          _ = (1 / Real.sqrt 3) * ((1 + Real.sqrt 3) / Real.sqrt (6 + 2 * Real.sqrt 3)) +
              (1 / Real.sqrt 3) * (1 / Real.sqrt (6 + 2 * Real.sqrt 3)) +
              (1 / Real.sqrt 3) * (1 / Real.sqrt (6 + 2 * Real.sqrt 3)) := by
            simp only [norm_mul, h1', h1, ha0, ha1]
          _ = (3 + Real.sqrt 3) / den := by dsimp [den]; ring
      have hsq_le : ‖_‖ ^ 2 ≤ ((3 + Real.sqrt 3) / den) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hden_sq : den ^ 2 = 18 + 6 * Real.sqrt 3 := by
        dsimp [den]; rw [mul_pow, hs3_sq, hd_sq]; ring
      have hlt1 : ((3 + Real.sqrt 3) / den) ^ 2 < 1 := by
        rw [div_pow, hden_sq, div_lt_one (by positivity)]
        nlinarith [hs3_sq]
      linarith
  exact ⟨hlt, not_stab_of_max_overlap_lt_one H3State H3_norm_sq hlt⟩

lemma T3_norm_sq : innerQutrit1 T3State T3State = 1 := by
  rw [innerQutrit1, sum_fin1_zmod3]
  have h01 : (1 : ZMod 3) ≠ 0 := by decide
  have h02 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (2 : ZMod 3) ≠ 1 := by decide
  simp only [T3State, Matrix.cons_val_zero, ↓reduceIte, h01, h02, h12]
  have hxi1 : starRingEnd ℂ xi9 * xi9 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_xi9, one_pow,
      Complex.ofReal_one]
  have hxi2 : xi9 * starRingEnd ℂ xi9 = 1 := by rw [mul_comm]; exact hxi1
  have hc3 : starRingEnd ℂ (1 / Real.sqrt 3 : ℂ) = (1 / Real.sqrt 3 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hs3 : (1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ)) = (1 / 3 : ℂ) := by
    simpa using inv_sqrt_mul_inv_sqrt 3 (by norm_num)
  simp only [map_mul, Complex.conj_conj, hc3]
  calc
    (1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ) +
        (starRingEnd ℂ xi9 * (1 / Real.sqrt 3 : ℂ)) * (xi9 * (1 / Real.sqrt 3 : ℂ)) +
        (xi9 * (1 / Real.sqrt 3 : ℂ)) * (starRingEnd ℂ xi9 * (1 / Real.sqrt 3 : ℂ))
        = ((1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ)) *
            (1 + (starRingEnd ℂ xi9 * xi9) + (xi9 * starRingEnd ℂ xi9)) := by ring
    _ = (1 / 3 : ℂ) * (1 + 1 + 1) := by rw [hs3, hxi1, hxi2]
    _ = 1 := by norm_num

private lemma complex_three_unit_normSq_lt_nine {w₀ w₁ w₂ : ℂ}
    (h0 : Complex.normSq w₀ = 1) (h1 : Complex.normSq w₁ = 1) (h2 : Complex.normSq w₂ = 1)
    (hne : w₀ ≠ w₁) : Complex.normSq (w₀ + w₁ + w₂) < 9 := by
  have hid : 3 * (Complex.normSq w₀ + Complex.normSq w₁ + Complex.normSq w₂) -
      Complex.normSq (w₀ + w₁ + w₂) =
      Complex.normSq (w₀ - w₁) + Complex.normSq (w₁ - w₂) + Complex.normSq (w₂ - w₀) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  have hpos : 0 < Complex.normSq (w₀ - w₁) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hn12 : 0 ≤ Complex.normSq (w₁ - w₂) := Complex.normSq_nonneg _
  have hn20 : 0 ≤ Complex.normSq (w₂ - w₀) := Complex.normSq_nonneg _
  rw [h0, h1, h2] at hid
  linarith

/-- **`[T1]` Qutrit `T_3` State Non-Stabilizer Theorem**:
Uses `9 - ‖w₀+w₁+w₂‖² = ‖w₀-w₁‖² + ‖w₁-w₂‖² + ‖w₂-w₀‖²` together with `w₁^3 = ω ≠ 1 = w₀^3`. -/
theorem t3_not_stabilizer :
    (∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ T3State‖ ^ 2 < 1) ∧
    ¬ IsQutritStabilizer 1 T3State := by
  have hlt : ∀ σ, IsQutritStabilizer 1 σ → ‖innerQutrit1 σ T3State‖ ^ 2 < 1 := by
    intro σ hσ
    rcases qutrit_single_stab_form hσ with ⟨v, u, hu, hvec⟩ | ⟨u, a, b, hu, hvec⟩
    · rw [innerQutrit1, sum_fin1_zmod3]
      have h01 : (1 : ZMod 3) ≠ 0 := by decide
      have h02 : (2 : ZMod 3) ≠ 0 := by decide
      have h12 : (2 : ZMod 3) ≠ 1 := by decide
      have hT0 : T3State ![0] = (1 / Real.sqrt 3 : ℂ) := by simp [T3State]
      have hT1 : T3State ![1] = xi9 * (1 / Real.sqrt 3 : ℂ) := by simp [T3State, h01]
      have hT2 : T3State ![2] = starRingEnd ℂ xi9 * (1 / Real.sqrt 3 : ℂ) := by
        simp [T3State, h02, h12]
      have hs3_c : ‖(1 / Real.sqrt 3 : ℂ)‖ ^ 2 = 1 / 3 := by
        rw [show (1 / Real.sqrt 3 : ℂ) = ((1 / Real.sqrt 3 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt (by norm_num)]
      have hv_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hv_cases v with rfl | rfl | rfl
      · have s0 : σ ![0] = u := by rw [hvec]; simp
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hT0, hT1, hT2]
        simp only [map_zero, zero_mul, add_zero, norm_mul, Complex.norm_conj, hu, one_mul, hs3_c]
        norm_num
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = u := by rw [hvec]; simp
        have s2 : σ ![2] = 0 := by rw [hvec]; exact if_neg (by decide)
        rw [s0, s1, s2, hT0, hT1, hT2]
        simp only [map_zero, zero_mul, zero_add, add_zero, norm_mul, Complex.norm_conj, hu,
          norm_xi9, one_mul, hs3_c]
        norm_num
      · have s0 : σ ![0] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s1 : σ ![1] = 0 := by rw [hvec]; exact if_neg (by decide)
        have s2 : σ ![2] = u := by rw [hvec]; simp
        rw [s0, s1, s2, hT0, hT1, hT2]
        simp only [map_zero, zero_mul, zero_add, norm_mul, Complex.norm_conj, hu, norm_xi9,
          one_mul, hs3_c]
        norm_num
    · rw [innerQutrit1, sum_fin1_zmod3]
      simp only [hvec, T3State, Matrix.cons_val_zero, ZMod.val_zero, ZMod.val_one]
      have h01 : (1 : ZMod 3) ≠ 0 := by decide
      have h02 : (2 : ZMod 3) ≠ 0 := by decide
      have h12 : (2 : ZMod 3) ≠ 1 := by decide
      simp only [↓reduceIte, h01, h02, h12, mul_zero, add_zero,
        zero_pow (by norm_num : 2 ≠ 0), one_pow, pow_zero, mul_one]
      let w₀ : ℂ := 1
      let w₁ : ℂ := starRingEnd ℂ (omega3 ^ (a.val + b.val)) * xi9
      let w₂ : ℂ := starRingEnd ℂ (omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
        starRingEnd ℂ xi9
      have hfac :
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ)) * (1 / Real.sqrt 3 : ℂ) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) * omega3 ^ (a.val + b.val)) * (xi9 * (1 / Real.sqrt 3 : ℂ)) +
          starRingEnd ℂ (u * (1 / Real.sqrt 3 : ℂ) *
            omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
            (starRingEnd ℂ xi9 * (1 / Real.sqrt 3 : ℂ)) =
          starRingEnd ℂ u * (1 / 3 : ℂ) * (w₀ + w₁ + w₂) := by
        have hc3 : starRingEnd ℂ (1 / Real.sqrt 3 : ℂ) = (1 / Real.sqrt 3 : ℂ) := by
          simp [Complex.conj_ofReal]
        have hs3 : (1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ)) = (1 / 3 : ℂ) := by
          simpa using inv_sqrt_mul_inv_sqrt 3 (by norm_num)
        simp only [map_mul, hc3]
        dsimp [w₀, w₁, w₂]
        calc
          starRingEnd ℂ u * (1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ) +
              starRingEnd ℂ u * (1 / Real.sqrt 3 : ℂ) * starRingEnd ℂ (omega3 ^ (a.val + b.val)) *
                (xi9 * (1 / Real.sqrt 3 : ℂ)) +
              starRingEnd ℂ u * (1 / Real.sqrt 3 : ℂ) *
                starRingEnd ℂ (omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
                (starRingEnd ℂ xi9 * (1 / Real.sqrt 3 : ℂ))
              = starRingEnd ℂ u * ((1 / Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3 : ℂ)) *
                  (1 + starRingEnd ℂ (omega3 ^ (a.val + b.val)) * xi9 +
                    starRingEnd ℂ (omega3 ^ (a.val * (2 : ZMod 3).val + b.val * (2 : ZMod 3).val ^ 2)) *
                      starRingEnd ℂ xi9) := by ring
          _ = starRingEnd ℂ u * (1 / 3 : ℂ) * (w₀ + w₁ + w₂) := by rw [hs3]
      have hw0 : Complex.normSq w₀ = 1 := by simp [w₀]
      have hw1 : Complex.normSq w₁ = 1 := by
        simp [w₁, Complex.normSq_eq_norm_sq, norm_omega3, norm_xi9]
      have hw2 : Complex.normSq w₂ = 1 := by
        simp [w₂, Complex.normSq_eq_norm_sq, norm_omega3, norm_xi9]
      have hne : w₀ ≠ w₁ := by
        intro heq
        have hcub := congrArg (fun z : ℂ => z ^ 3) heq
        have hw1_cub : w₁ ^ 3 = omega3 := by
          dsimp [w₁]
          rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (a.val + b.val) 3, pow_mul, omega3_cubed,
            one_pow, map_one, one_mul, xi9_cubed]
        have hw0_cub : w₀ ^ 3 = 1 := by simp [w₀]
        rw [hw0_cub, hw1_cub] at hcub
        exact omega3_ne_one hcub.symm
      have h9 := complex_three_unit_normSq_lt_nine hw0 hw1 hw2 hne
      rw [hfac, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_conj, Complex.normSq_eq_norm_sq u, hu, one_pow, one_mul]
      have h19 : Complex.normSq (1 / 3 : ℂ) = 1 / 9 := by
        rw [Complex.normSq_eq_norm_sq]; norm_num
      rw [h19]
      linarith
  exact ⟨hlt, not_stab_of_max_overlap_lt_one T3State T3_norm_sq hlt⟩

end QuditStabilizerRank
