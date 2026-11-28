import QuditStabilizerRank.SmallWitnesses
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.BigOperators.Fin

/-!
# `[T1]` Qudit Tensor Powers, Computational-Basis Suffix Projection & Stabilizer Closure

This module provides the unconditional (`[T1]`) stabilizer projection infrastructure:
1. `quditTensorPow` and `HasExactStabDecomp` (matching `EuclideanStarBridge`).
2. `StabClosedUnderSuffixProj`: closure of a stabilizer family under computational-basis
   projection on a suffix register.
3. Explicit nonzero computational-basis amplitude witnesses (`w3_nonzero_entry`,
   `s3_nonzero_entry`, `n3_nonzero_entry`, `h3_nonzero_entry`, `t3_nonzero_entry`).
4. `ketZero (p m : ℕ)` and its stabilizer proofs `ketZero_isQubitStabilizer` and
   `ketZero_isQutritStabilizer`.
5. `isQubitStabilizer_proj_suffix` and `isQutritStabilizer_proj_suffix`.
6. `quditTensorPow_proj_decomp`: reducing exact stabilizer rank of `ψ^{⊗ n}` to `ψ^{⊗ m}`
   for `m ≤ n` whenever `ψ` has at least one nonzero amplitude and `IsStab` is closed under
   suffix computational-basis projections.
-/

noncomputable section

namespace QuditStabilizerRank

/-! ## Part 1: Tensor Powers, Exact Decompositions & Suffix Projection Closure -/

/-- `m`-copy tensor product state `ψ^{⊗ m} : (Fin (m * k) → ZMod p) → ℂ`. -/
def quditTensorPow {p k : ℕ} (ψ : (Fin k → ZMod p) → ℂ) (m : ℕ) :
    (Fin (m * k) → ZMod p) → ℂ := fun x =>
  ∏ i : Fin m, ψ fun j : Fin k =>
    x ⟨i.1 * k + j.1, by
      have hi : i.1 + 1 ≤ m := i.isLt
      calc
        i.1 * k + j.1 < i.1 * k + k := Nat.add_lt_add_left j.isLt _
        _ = (i.1 + 1) * k := by ring
        _ ≤ m * k := Nat.mul_le_mul_right k hi⟩

/-- Generic exact stabilizer decomposition predicate for a stabilizer family `IsStab`
over prime field `ZMod p`. Notice `StabilizerDecompQubit` and `StabilizerDecompQutrit`
match this definitionally for `IsQubitStabilizer` and `IsQutritStabilizer`. -/
def HasExactStabDecomp {p : ℕ} (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop)
    (n : ℕ) (ψ : (Fin n → ZMod p) → ℂ) (R : ℕ) : Prop :=
  ∃ (c : Fin R → ℂ) (σ : Fin R → (Fin n → ZMod p) → ℂ),
    (∀ i, IsStab n (σ i)) ∧ ψ = ∑ i, c i • σ i

/-- A prime-`p` stabilizer family `IsStab` is closed under suffix computational-basis
projection if fixing the last `r` qudits to any basis state `y₀ : Fin r → ZMod p` yields
a scalar multiple `α • τ` of an `m`-qudit stabilizer state `τ` (allowing `α = 0`). -/
def StabClosedUnderSuffixProj {p : ℕ}
    (IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop) : Prop :=
  ∀ (m r : ℕ) (σ : (Fin (m + r) → ZMod p) → ℂ) (y₀ : Fin r → ZMod p),
    IsStab (m + r) σ →
    ∃ (α : ℂ) (τ : (Fin m → ZMod p) → ℂ),
      IsStab m τ ∧ (fun x : Fin m → ZMod p => σ (Fin.append x y₀)) = α • τ

/-! ## Part 2: Explicit Nonzero Basis Witnesses & `|0⟩^{⊗ m}` -/

theorem w3_nonzero_entry : W3State ![0, 0, 1] ≠ 0 := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [W3State, hs]

theorem s3_nonzero_entry : S3State ![1] ≠ 0 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [S3State, hs]

theorem n3_nonzero_entry : N3State ![0] ≠ 0 := by
  have hs : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [N3State, hs]

theorem h3_nonzero_entry : H3State ![0] ≠ 0 := by
  have h1 : ((1 + Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + Real.sqrt 3 : ℝ) ≠ 0)
  have h2 : (Real.sqrt (6 + 2 * Real.sqrt 3) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt (6 + 2 * Real.sqrt 3) ≠ 0)
  simp only [H3State, Matrix.cons_val_zero, ↓reduceIte, ne_eq]
  exact div_ne_zero h1 h2

theorem t3_nonzero_entry : T3State ![0] ≠ 0 := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [T3State, hs]

/-- Computational-basis `|0⟩^{⊗ m}` state on `m` prime-`p` qudits. -/
def ketZero (p m : ℕ) : (Fin m → ZMod p) → ℂ := fun x =>
  if x = 0 then 1 else 0

theorem ketZero_isQubitStabilizer (m : ℕ) : IsQubitStabilizer m (ketZero 2 m) := by
  refine ⟨{
    k := 0
    hk := Nat.zero_le m
    M := 0
    hM := fun a b _ => funext fun i => Fin.elim0 i
    shift := 0
    u := 1
    hu := by simp
    lin := 0
    quad := 0 }, ?_⟩
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [ketZero, QubitStabParam.toVec]
  · have hne : ¬∃ c : Fin 0 → ZMod 2, x = 0 + (0 : (Fin 0 → ZMod 2) →ₗ[ZMod 2] _) c := by
      rintro ⟨c, rfl⟩
      exact hx (by simp)
    simp [ketZero, QubitStabParam.toVec, hx]

theorem ketZero_isQutritStabilizer (m : ℕ) : IsQutritStabilizer m (ketZero 3 m) := by
  refine ⟨{
    k := 0
    hk := Nat.zero_le m
    M := 0
    hM := fun a b _ => funext fun i => Fin.elim0 i
    shift := 0
    u := 1
    hu := by simp
    lin := 0
    quad := 0 }, ?_⟩
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [ketZero, QutritStabParam.toVec]
  · have hne : ¬∃ c : Fin 0 → ZMod 3, x = 0 + (0 : (Fin 0 → ZMod 3) →ₗ[ZMod 3] _) c := by
      rintro ⟨c, rfl⟩
      exact hx (by simp)
    simp [ketZero, QutritStabParam.toVec, hx]

/-! ## Part 3: Shared Linear-Algebraic Suffix-Projection Helpers -/

private def projLeft (q m r : ℕ) :
    (Fin (m + r) → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q) where
  toFun v i := v (Fin.castAdd r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projRight (q m r : ℕ) :
    (Fin (m + r) → ZMod q) →ₗ[ZMod q] (Fin r → ZMod q) where
  toFun v j := v (Fin.natAdd m j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projLeft_append (q m r : ℕ) (x : Fin m → ZMod q) (y : Fin r → ZMod q) :
    projLeft q m r (Fin.append x y) = x := by
  ext i
  exact Fin.append_left x y i

private lemma projRight_append (q m r : ℕ) (x : Fin m → ZMod q) (y : Fin r → ZMod q) :
    projRight q m r (Fin.append x y) = y := by
  ext j
  exact Fin.append_right x y j

private lemma eq_iff_projLeft_projRight {q m r : ℕ} (v w : Fin (m + r) → ZMod q) :
    v = w ↔ projLeft q m r v = projLeft q m r w ∧ projRight q m r v = projRight q m r w := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hl, hr⟩
    ext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · exact congrFun hl i
    · exact congrFun hr j

private structure SuffixProjLinear (q m r k : ℕ)
    (M : (Fin k → ZMod q) →ₗ[ZMod q] (Fin (m + r) → ZMod q))
    (shift : Fin (m + r) → ZMod q) (y₀ : Fin r → ZMod q) (c₀ : Fin k → ZMod q) where
  k' : ℕ
  hk'_m : k' ≤ m
  hk'_k : k' ≤ k
  L : (Fin k' → ZMod q) →ₗ[ZMod q] (Fin k → ZMod q)
  hL_inj : Function.Injective L
  M' : (Fin k' → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q)
  hM' : Function.Injective M'
  shift' : Fin m → ZMod q
  A : Fin k → Fin k' → ZMod q
  hL_apply : ∀ c' i, L c' i = ∑ a : Fin k', A i a * c' a
  h_iff : ∀ (x : Fin m → ZMod q) (c : Fin k → ZMod q),
    Fin.append x y₀ = shift + M c ↔ ∃ c' : Fin k' → ZMod q, x = shift' + M' c' ∧ c = c₀ + L c'

private def mkSuffixProjLinear {q m r k : ℕ} [Fact q.Prime]
    (M : (Fin k → ZMod q) →ₗ[ZMod q] (Fin (m + r) → ZMod q))
    (hM : Function.Injective M)
    (shift : Fin (m + r) → ZMod q) (y₀ : Fin r → ZMod q) (c₀ : Fin k → ZMod q)
    (hc₀ : projRight q m r (M c₀) = y₀ - projRight q m r shift) :
    SuffixProjLinear q m r k M shift y₀ c₀ :=
  let M₂ : (Fin k → ZMod q) →ₗ[ZMod q] (Fin r → ZMod q) := (projRight q m r).comp M
  let M₁ : (Fin k → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q) := (projLeft q m r).comp M
  let K : Submodule (ZMod q) (Fin k → ZMod q) := LinearMap.ker M₂
  let B := Module.finBasis (ZMod q) K
  let L : (Fin (Module.finrank (ZMod q) K) → ZMod q) →ₗ[ZMod q] (Fin k → ZMod q) :=
    K.subtype.comp B.equivFun.symm.toLinearMap
  have hL_inj : Function.Injective L :=
    Subtype.val_injective.comp B.equivFun.symm.injective
  have hL_mem : ∀ c', L c' ∈ K := fun c' => (B.equivFun.symm c').2
  have hM₁_res_inj : Function.Injective (M₁.domRestrict K) := by
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ hd
    have h1 : M₁ (d₁ - d₂) = 0 := by
      have := sub_eq_zero.mpr hd
      simpa [M₁, map_sub] using this
    have h2 : M₂ (d₁ - d₂) = 0 := (K.sub_mem hd₁ hd₂)
    have hM_zero : M (d₁ - d₂) = 0 := by
      rw [eq_iff_projLeft_projRight]
      exact ⟨h1, h2⟩
    have hd_eq : d₁ = d₂ := sub_eq_zero.mp (hM (hM_zero.trans (map_zero M).symm))
    exact Subtype.ext hd_eq
  have hk'_m : Module.finrank (ZMod q) K ≤ m := by
    calc
      Module.finrank (ZMod q) K ≤ Module.finrank (ZMod q) (Fin m → ZMod q) :=
        LinearMap.finrank_le_finrank_of_injective hM₁_res_inj
      _ = m := (Module.finrank_eq_card_basis (Pi.basisFun (ZMod q) (Fin m))).trans (Fintype.card_fin m)
  have hk'_k : Module.finrank (ZMod q) K ≤ k := by
    calc
      Module.finrank (ZMod q) K ≤ Module.finrank (ZMod q) (Fin k → ZMod q) :=
        LinearMap.finrank_le_finrank_of_injective (Submodule.subtype_injective K)
      _ = k := (Module.finrank_eq_card_basis (Pi.basisFun (ZMod q) (Fin k))).trans (Fintype.card_fin k)
  let M' : (Fin (Module.finrank (ZMod q) K) → ZMod q) →ₗ[ZMod q] (Fin m → ZMod q) :=
    M₁.comp L
  have hM' : Function.Injective M' := by
    intro c₁ c₂ hc
    have hres : M₁.domRestrict K ⟨L c₁, hL_mem c₁⟩ = M₁.domRestrict K ⟨L c₂, hL_mem c₂⟩ := hc
    have hL_eq : L c₁ = L c₂ := congrArg Subtype.val (hM₁_res_inj hres)
    exact hL_inj hL_eq
  { k' := Module.finrank (ZMod q) K
    hk'_m := hk'_m
    hk'_k := hk'_k
    L := L
    hL_inj := hL_inj
    M' := M'
    hM' := hM'
    shift' := projLeft q m r shift + M₁ c₀
    A := fun i a => (B a : Fin k → ZMod q) i
    hL_apply := fun c' i => by
      have hsym : B.equivFun.symm c' = ∑ a, c' a • B a := B.equivFun_symm_apply c'
      change ((B.equivFun.symm c' : K) : Fin k → ZMod q) i = _
      rw [hsym]
      simp [Finset.sum_apply, smul_eq_mul, mul_comm]
    h_iff := fun x c => by
      rw [eq_iff_projLeft_projRight, projLeft_append, projRight_append]
      simp only [map_add]
      constructor
      · rintro ⟨hl, hr⟩
        have hsub : c - c₀ ∈ K := by
          change M₂ (c - c₀) = 0
          rw [map_sub]
          have hMc : projRight q m r (M c) = y₀ - projRight q m r shift :=
            eq_sub_of_add_eq' hr.symm
          change projRight q m r (M c) - projRight q m r (M c₀) = 0
          rw [hMc, hc₀, sub_self]
        let c' := B.equivFun ⟨c - c₀, hsub⟩
        have hLc' : L c' = c - c₀ :=
          congrArg Subtype.val (B.equivFun.symm_apply_apply ⟨c - c₀, hsub⟩)
        have hc_eq : c = c₀ + L c' := by rw [hLc', add_sub_cancel]
        refine ⟨c', ?_, hc_eq⟩
        rw [hl, hc_eq, map_add, map_add]
        change projLeft q m r shift + (M₁ c₀ + M' c') = (projLeft q m r shift + M₁ c₀) + M' c'
        abel
      · rintro ⟨c', hx, hc_eq⟩
        constructor
        · rw [hx, hc_eq, map_add, map_add]
          change (projLeft q m r shift + M₁ c₀) + M' c' = projLeft q m r shift + (M₁ c₀ + M' c')
          abel
        · rw [hc_eq, map_add, map_add]
          have hker : projRight q m r (M (L c')) = 0 := hL_mem c'
          change y₀ = projRight q m r shift + (projRight q m r (M c₀) + projRight q m r (M (L c')))
          rw [hker, hc₀, add_zero, add_sub_cancel] }

/-! ## Part 4: Phase-Polynomial Helpers for Qubits (`ZMod 2` / `ZMod 4`) and Qutrits (`ZMod 3`) -/

private lemma complex_I_pow_mod (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  have h4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have h : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  conv_lhs => rw [← h, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma complex_I_pow_eq_of_zmod4 {a b : ℕ} (h : (a : ZMod 4) = (b : ZMod 4)) :
    Complex.I ^ a = Complex.I ^ b := by
  have hmod : a % 4 = b % 4 := by
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using this
  rw [complex_I_pow_mod a, complex_I_pow_mod b, hmod]

private lemma neg_one_pow_mod (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  have h : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  conv_lhs => rw [← h, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_eq_of_zmod2 {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hmod : a % 2 = b % 2 := by
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using this
  rw [neg_one_pow_mod a, neg_one_pow_mod b, hmod]

private lemma omega3_pow_eq_of_zmod3 {a b : ℕ} (h : (a : ZMod 3) = (b : ZMod 3)) :
    omega3 ^ a = omega3 ^ b := by
  have hmod : a % 3 = b % 3 := by
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using this
  rw [omega3_pow_mod a, omega3_pow_mod b, hmod]

private lemma nat_mod_two_cast_zmod4 (n : ℕ) :
    ((n % 2 : ℕ) : ZMod 4) = (n : ZMod 4) + (2 : ZMod 4) * ((n * (n - 1) / 2 : ℕ) : ZMod 4) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by norm_num)]
    rw [hmod, hdiv, Nat.cast_zero]
    symm
    have heq : 2 * k + 2 * (k * (2 * k - 1)) = 4 * (k * k) := by
      cases k with
      | zero => rfl
      | succ k' =>
        have h1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [h1]
        ring
    calc
      ((2 * k : ℕ) : ZMod 4) + (2 : ZMod 4) * ((k * (2 * k - 1) : ℕ) : ZMod 4)
          = ((2 * k + 2 * (k * (2 * k - 1)) : ℕ) : ZMod 4) := by push_cast; ring
      _ = ((4 * (k * k) : ℕ) : ZMod 4) := by rw [heq]
      _ = 0 := by rw [Nat.cast_mul, Nat.cast_ofNat, h4, zero_mul]
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1, mul_comm 2 k, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    rw [hmod, hdiv, Nat.cast_one]
    symm
    have heq : (2 * k + 1) + 2 * ((2 * k + 1) * k) = 4 * (k * k + k) + 1 := by ring
    calc
      ((2 * k + 1 : ℕ) : ZMod 4) + (2 : ZMod 4) * (((2 * k + 1) * k : ℕ) : ZMod 4)
          = (((2 * k + 1) + 2 * ((2 * k + 1) * k) : ℕ) : ZMod 4) := by push_cast; ring
      _ = ((4 * (k * k + k) + 1 : ℕ) : ZMod 4) := by rw [heq]
      _ = 1 := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h4, zero_mul, zero_add, Nat.cast_one]

private lemma nat_idempotent_sum_sq {ι : Type*} (s : Finset ι) [LinearOrder ι]
    (t : ι → ℕ) (ht : ∀ a, t a * t a = t a) :
    (∑ a ∈ s, t a) ^ 2 = (∑ a ∈ s, t a) + 2 * ∑ a ∈ s, ∑ a' ∈ s, if a < a' then t a * t a' else 0 := by
  have hsq : (∑ a ∈ s, t a) ^ 2 = ∑ a ∈ s, ∑ a' ∈ s, t a * t a' := by
    rw [pow_two, Finset.sum_mul_sum]
  have hsplit : (∑ a ∈ s, ∑ a' ∈ s, t a * t a') =
      (∑ a ∈ s, ∑ a' ∈ s, if a < a' then t a * t a' else 0) +
      (∑ a ∈ s, ∑ a' ∈ s, if a = a' then t a * t a' else 0) +
      (∑ a ∈ s, ∑ a' ∈ s, if a' < a then t a * t a' else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rcases lt_trichotomy a a' with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hdiag : (∑ a ∈ s, ∑ a' ∈ s, if a = a' then t a * t a' else 0) = ∑ a ∈ s, t a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [ha, ht a]
  have hrev : (∑ a ∈ s, ∑ a' ∈ s, if a' < a then t a * t a' else 0) =
      ∑ a ∈ s, ∑ a' ∈ s, if a < a' then t a * t a' else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hsq, hsplit, hdiag, hrev]
  ring

private lemma nat_choose2_affine_idempotent {k' : ℕ}
    (b : ℕ) (hb : b * b = b) (t : Fin k' → ℕ) (ht : ∀ a, t a * t a = t a) :
    let N := b + ∑ a : Fin k', t a
    N * (N - 1) / 2 =
      b * (∑ a : Fin k', t a) +
        ∑ a : Fin k', ∑ a' : Fin k', if a < a' then t a * t a' else 0 := by
  intro N
  set S := ∑ a : Fin k', t a
  set P := ∑ a : Fin k', ∑ a' : Fin k', if a < a' then t a * t a' else 0
  have hS2 : S ^ 2 = S + 2 * P := nat_idempotent_sum_sq Finset.univ t ht
  have hN2 : N ^ 2 = N + 2 * (b * S + P) := by
    dsimp [N]
    calc
      (b + S) ^ 2 = b * b + 2 * b * S + S ^ 2 := by ring
      _ = b + 2 * b * S + (S + 2 * P) := by rw [hb, hS2]
      _ = (b + S) + 2 * (b * S + P) := by ring
  have hN_mul : N * (N - 1) = N ^ 2 - N := by
    rw [pow_two]
    generalize N = M
    cases M with
    | zero => rfl
    | succ m =>
      have h1 : (m + 1) * (m + 1) = (m + 1) + (m + 1) * m := by ring
      have h2 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [h2]
      omega
  have hmul : N * (N - 1) = 2 * (b * S + P) := by
    rw [hN_mul, hN2, Nat.add_sub_cancel_left]
  rw [hmul, Nat.mul_div_right _ (by norm_num)]

private lemma zmod2_val_mul (x y : ZMod 2) : (x * y).val = x.val * y.val := by
  fin_cases x <;> fin_cases y <;> decide

private lemma zmod2_val_idem (x : ZMod 2) : x.val * x.val = x.val := by
  fin_cases x <;> decide

private lemma zmod2_self_mul (x : ZMod 2) : x * x = x := by
  have h : ∀ y : ZMod 2, y * y = y := by decide
  exact h x

private lemma zmod2_val_cast_zmod4_affine {k' : ℕ} (b : ZMod 2) (A : Fin k' → ZMod 2)
    (c' : Fin k' → ZMod 2) :
    ((b + ∑ a : Fin k', A a * c' a).val : ZMod 4) =
      (b.val : ZMod 4) +
      ∑ a : Fin k', ((1 + 2 * b.val : ℕ) : ZMod 4) * ((A a).val : ZMod 4) * ((c' a).val : ZMod 4) +
      (2 : ZMod 4) * ∑ a : Fin k', ∑ a' : Fin k',
        if a < a' then ((A a * A a').val : ZMod 4) * ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4)
        else 0 := by
  let t : Fin k' → ℕ := fun a => (A a).val * (c' a).val
  let N : ℕ := b.val + ∑ a : Fin k', t a
  have hval_mod : (b + ∑ a : Fin k', A a * c' a).val = N % 2 := by
    have hz : b + ∑ a : Fin k', A a * c' a = (N : ZMod 2) := by
      dsimp [N, t]
      push_cast
      simp
    rw [hz, ZMod.val_natCast]
  have ht_idem : ∀ a, t a * t a = t a := fun a => by
    dsimp [t]
    calc
      ((A a).val * (c' a).val) * ((A a).val * (c' a).val)
          = ((A a).val * (A a).val) * ((c' a).val * (c' a).val) := by ring
      _ = (A a).val * (c' a).val := by rw [zmod2_val_idem, zmod2_val_idem]
  have hch := nat_choose2_affine_idempotent b.val (zmod2_val_idem b) t ht_idem
  rw [hval_mod, nat_mod_two_cast_zmod4 N, hch]
  dsimp [N, t]
  push_cast
  simp only [zmod2_val_mul]
  have h1 : (∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) +
      (2 : ZMod 4) * ((b.val : ZMod 4) * ∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) =
      ∑ a : Fin k', (1 + 2 * (b.val : ZMod 4)) * ((A a).val : ZMod 4) * ((c' a).val : ZMod 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : (2 : ZMod 4) * ∑ a : Fin k', ∑ a' : Fin k',
      (if a < a' then ((A a).val : ZMod 4) * ((c' a).val : ZMod 4) *
        (((A a').val : ZMod 4) * ((c' a').val : ZMod 4)) else 0) =
      (2 : ZMod 4) * ∑ a : Fin k', ∑ a' : Fin k',
        if a < a' then ((A a).val : ZMod 4) * ((A a').val : ZMod 4) *
          ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0 := by
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> ring
  calc
    (b.val : ZMod 4) + (∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) +
        (2 : ZMod 4) * ((b.val : ZMod 4) * (∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) +
          ∑ a : Fin k', ∑ a' : Fin k',
            if a < a' then ((A a).val : ZMod 4) * ((c' a).val : ZMod 4) *
              (((A a').val : ZMod 4) * ((c' a').val : ZMod 4)) else 0)
        = (b.val : ZMod 4) +
            ((∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) +
              (2 : ZMod 4) * ((b.val : ZMod 4) * ∑ a : Fin k', ((A a).val : ZMod 4) * ((c' a).val : ZMod 4))) +
            (2 : ZMod 4) * ∑ a : Fin k', ∑ a' : Fin k',
              if a < a' then ((A a).val : ZMod 4) * ((c' a).val : ZMod 4) *
                (((A a').val : ZMod 4) * ((c' a').val : ZMod 4)) else 0 := by ring
    _ = (b.val : ZMod 4) +
          (∑ a : Fin k', (1 + 2 * (b.val : ZMod 4)) * ((A a).val : ZMod 4) * ((c' a).val : ZMod 4)) +
          (2 : ZMod 4) * ∑ a : Fin k', ∑ a' : Fin k',
            if a < a' then ((A a).val : ZMod 4) * ((A a').val : ZMod 4) *
              ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0 := by rw [h1, h2]
    _ = _ := by
      simp only [Nat.cast_mul]

private lemma sum4_swap {R : Type*} [AddCommMonoid R] {k k' : ℕ}
    (f : Fin k → Fin k → Fin k' → Fin k' → R) :
    (∑ i : Fin k, ∑ j : Fin k, ∑ a : Fin k', ∑ b : Fin k', f i j a b) =
      ∑ a : Fin k', ∑ b : Fin k', ∑ i : Fin k, ∑ j : Fin k, f i j a b := by
  calc
    (∑ i : Fin k, ∑ j : Fin k, ∑ a : Fin k', ∑ b : Fin k', f i j a b)
        = ∑ i : Fin k, ∑ a : Fin k', ∑ j : Fin k, ∑ b : Fin k', f i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : Fin k', ∑ i : Fin k, ∑ j : Fin k, ∑ b : Fin k', f i j a b := Finset.sum_comm
    _ = ∑ a : Fin k', ∑ i : Fin k, ∑ b : Fin k', ∑ j : Fin k, f i j a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : Fin k', ∑ b : Fin k', ∑ i : Fin k, ∑ j : Fin k, f i j a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm

private lemma inv_sqrt_pow_split (b : ℝ) (hb : 0 < b) {k' k : ℕ} (hk : k' ≤ k) :
    (1 / Real.sqrt (b ^ k) : ℂ) =
      (1 / Real.sqrt (b ^ (k - k')) : ℂ) * (1 / Real.sqrt (b ^ k') : ℂ) := by
  have hadd : (k - k') + k' = k := Nat.sub_add_cancel hk
  have hpow : b ^ k = b ^ (k - k') * b ^ k' := by rw [← pow_add, hadd]
  rw [hpow, Real.sqrt_mul (pow_nonneg hb.le _)]
  push_cast
  ring

/-! ## Part 5: Suffix Projection Closure for Qubits and Qutrits -/

theorem isQubitStabilizer_proj_suffix : StabClosedUnderSuffixProj IsQubitStabilizer := by
  intro m r σ y₀ hσ
  rcases hσ with ⟨p, rfl⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  by_cases hex₀ : ∃ c₀ : Fin p.k → ZMod 2, projRight 2 m r (p.M c₀) = y₀ - projRight 2 m r p.shift
  · rcases hex₀ with ⟨c₀, hc₀⟩
    let d := mkSuffixProjLinear p.M p.hM p.shift y₀ c₀ hc₀
    let linFromLin : Fin d.k' → ZMod 4 := fun a =>
      ∑ i : Fin p.k, p.lin i * ((1 + 2 * (c₀ i).val : ℕ) : ZMod 4) * ((d.A i a).val : ZMod 4)
    let quadFromLin : Fin d.k' → Fin d.k' → ZMod 2 := fun a a' =>
      ∑ i : Fin p.k, ((p.lin i).val : ZMod 2) * d.A i a * d.A i a'
    let Qraw : Fin d.k' → Fin d.k' → ZMod 2 := fun a a' =>
      ∑ i : Fin p.k, ∑ j : Fin p.k,
        if i < j then p.quad i j * d.A i a * d.A j a' else 0
    let linFromQuad : Fin d.k' → ZMod 2 := fun a =>
      Qraw a a +
      ∑ i : Fin p.k, ∑ j : Fin p.k,
        if i < j then p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) else 0
    let lin' : Fin d.k' → ZMod 4 := fun a =>
      linFromLin a + 2 * ((linFromQuad a).val : ZMod 4)
    let quad' : Fin d.k' → Fin d.k' → ZMod 2 := fun a a' =>
      quadFromLin a a' + Qraw a a' + Qraw a' a
    let constLin : ZMod 4 := ∑ i : Fin p.k, p.lin i * ((c₀ i).val : ZMod 4)
    let constQuad : ZMod 2 :=
      ∑ i : Fin p.k, ∑ j : Fin p.k,
        if i < j then p.quad i j * c₀ i * c₀ j else 0
    let phaseConst : ℂ := Complex.I ^ constLin.val * (-1 : ℂ) ^ constQuad.val
    have hphaseConst : ‖phaseConst‖ = 1 := by
      dsimp [phaseConst]
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_I, norm_neg, norm_one, one_pow, one_pow, mul_one]
    let u' : ℂ := p.u * phaseConst
    have hu' : ‖u'‖ = 1 := by
      dsimp [u']
      rw [norm_mul, p.hu, hphaseConst, mul_one]
    let p' : QubitStabParam m :=
      { k := d.k'
        hk := d.hk'_m
        M := d.M'
        hM := d.hM'
        shift := d.shift'
        u := u'
        hu := hu'
        lin := lin'
        quad := quad' }
    let α : ℂ := (1 / Real.sqrt ((2 : ℝ) ^ (p.k - d.k')) : ℂ)
    refine ⟨α, p'.toVec, ⟨p', rfl⟩, ?_⟩
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : ∃ c : Fin p.k → ZMod 2, Fin.append x y₀ = p.shift + p.M c
    · have hx' : ∃ c' : Fin d.k' → ZMod 2, x = p'.shift + p'.M c' := by
        rcases hx with ⟨c, hc⟩
        rcases (d.h_iff x c).mp hc with ⟨c', hxc', _⟩
        exact ⟨c', hxc'⟩
      dsimp only [QubitStabParam.toVec]
      rw [dif_pos hx, dif_pos hx']
      let c := Classical.choose hx
      let c' := Classical.choose hx'
      have hc_spec : Fin.append x y₀ = p.shift + p.M c := Classical.choose_spec hx
      have hc'_spec : x = d.shift' + d.M' c' := Classical.choose_spec hx'
      have hc_eq : c = c₀ + d.L c' := by
        rcases (d.h_iff x c).mp hc_spec with ⟨c'', hxc'', hcc''⟩
        have h_eq : d.shift' + d.M' c'' = d.shift' + d.M' c' := hxc''.symm.trans hc'_spec
        have hc''_eq : c'' = c' := d.hM' (add_left_cancel h_eq)
        simpa [hc''_eq] using hcc''
      have hc_coord : ∀ i : Fin p.k, c i = c₀ i + ∑ a : Fin d.k', d.A i a * c' a := fun i => by
        rw [hc_eq]
        simp [d.hL_apply]
      have h4_zero : (4 : ZMod 4) = 0 := by decide
      -- Linear-phase identity mod 4
      have hlin_mod4 :
          ((∑ i : Fin p.k, (p.lin i).val * (c i).val : ℕ) : ZMod 4) =
          constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) +
          (2 : ZMod 4) * ((∑ a : Fin d.k', ∑ a' : Fin d.k',
            if a < a' then (quadFromLin a a').val * (c' a).val * (c' a').val else 0 : ℕ) : ZMod 4) := by
        have hstep : ∀ i : Fin p.k,
            ((p.lin i).val : ZMod 4) * ((c i).val : ZMod 4) =
            p.lin i * ((c₀ i).val : ZMod 4) +
            ∑ a : Fin d.k', p.lin i * ((1 + 2 * (c₀ i).val : ℕ) : ZMod 4) *
              ((d.A i a).val : ZMod 4) * ((c' a).val : ZMod 4) +
            (2 : ZMod 4) * ∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then p.lin i * ((d.A i a * d.A i a').val : ZMod 4) *
                ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0 := fun i => by
          rw [hc_coord i, zmod2_val_cast_zmod4_affine, ZMod.natCast_zmod_val]
          simp only [mul_add, Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun a _ => by ring
          · refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun a' _ => ?_
            split_ifs <;> ring
        have hS1 : (∑ i : Fin p.k, ∑ a : Fin d.k',
            p.lin i * ((1 + 2 * (c₀ i).val : ℕ) : ZMod 4) *
              ((d.A i a).val : ZMod 4) * ((c' a).val : ZMod 4)) =
            ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [linFromLin]
          rw [Finset.sum_mul]
        have hS2 : (∑ i : Fin p.k, (2 : ZMod 4) * ∑ a : Fin d.k', ∑ a' : Fin d.k',
            if a < a' then p.lin i * ((d.A i a * d.A i a').val : ZMod 4) *
              ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0) =
            (2 : ZMod 4) * ((∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then (quadFromLin a a').val * (c' a).val * (c' a').val else 0 : ℕ) : ZMod 4) := by
          have hparity : ∀ (n : ℕ), (2 : ZMod 4) * ((n % 2 : ℕ) : ZMod 4) = (2 : ZMod 4) * (n : ZMod 4) := by
            intro n
            rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
            · have h0 : (2 * k) % 2 = 0 := by omega
              rw [h0, Nat.cast_zero, mul_zero]
              push_cast
              calc (0 : ZMod 4) = (4 : ZMod 4) * (k : ZMod 4) := by rw [h4_zero, zero_mul]
                _ = (2 : ZMod 4) * ((2 : ZMod 4) * (k : ZMod 4)) := by ring
            · have h1 : (2 * k + 1) % 2 = 1 := by omega
              rw [h1, Nat.cast_one, mul_one]
              push_cast
              calc (2 : ZMod 4) = (2 : ZMod 4) + (4 : ZMod 4) * (k : ZMod 4) := by
                    rw [h4_zero, zero_mul, add_zero]
                _ = (2 : ZMod 4) * (2 * (k : ZMod 4) + 1) := by ring
          rw [← Finset.mul_sum]
          have hswap_inner : (∑ i : Fin p.k, ∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then p.lin i * ((d.A i a * d.A i a').val : ZMod 4) *
                ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0) =
              ∑ a : Fin d.k', ∑ a' : Fin d.k', ∑ i : Fin p.k,
                if a < a' then p.lin i * ((d.A i a * d.A i a').val : ZMod 4) *
                  ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hswap_inner]
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          by_cases ha : a < a'
          · simp only [if_pos ha]
            let N := ∑ i : Fin p.k, (p.lin i).val * (d.A i a * d.A i a').val
            have hN_eq : quadFromLin a a' = (N : ZMod 2) := by
              dsimp [quadFromLin, N]
              push_cast
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [mul_assoc]
            have hq2 : (2 : ZMod 4) * ((quadFromLin a a').val : ZMod 4) =
                (2 : ZMod 4) * ∑ i : Fin p.k, p.lin i * ((d.A i a * d.A i a').val : ZMod 4) := by
              rw [hN_eq, ZMod.val_natCast, hparity N]
              dsimp [N]
              push_cast
              congr 1
              refine Finset.sum_congr rfl fun i _ => by simp
            calc
              (2 : ZMod 4) * ∑ i : Fin p.k,
                  p.lin i * ((d.A i a * d.A i a').val : ZMod 4) *
                    ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4)
                  = ((2 : ZMod 4) * ∑ i : Fin p.k,
                      p.lin i * ((d.A i a * d.A i a').val : ZMod 4)) *
                      ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
              _ = ((2 : ZMod 4) * ((quadFromLin a a').val : ZMod 4)) *
                    ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4) := by rw [← hq2]
              _ = (2 : ZMod 4) * (((quadFromLin a a').val : ZMod 4) *
                    ((c' a).val : ZMod 4) * ((c' a').val : ZMod 4)) := by ring
          · simp [ha]
        have hLHS_cast : ((∑ i : Fin p.k, (p.lin i).val * (c i).val : ℕ) : ZMod 4) =
            ∑ i : Fin p.k, ((p.lin i).val : ZMod 4) * ((c i).val : ZMod 4) := by push_cast; rfl
        rw [hLHS_cast]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [hS1, hS2]
      -- Quadratic-phase identity mod 2
      let E_orig : ℕ := ∑ i : Fin p.k, ∑ j : Fin p.k,
        if i < j then (p.quad i j).val * (c i).val * (c j).val else 0
      let E_linQuad : ℕ := ∑ a : Fin d.k', (linFromQuad a).val * (c' a).val
      let E_quadOnly : ℕ := ∑ a : Fin d.k', ∑ a' : Fin d.k',
        if a < a' then (Qraw a a' + Qraw a' a).val * (c' a).val * (c' a').val else 0
      have hquad_mod2 : (E_orig : ZMod 2) = ((constQuad.val + E_linQuad + E_quadOnly : ℕ) : ZMod 2) := by
        have hstepQ : ∀ i j : Fin p.k,
            (if i < j then p.quad i j * c i * c j else 0) =
            (if i < j then p.quad i j * c₀ i * c₀ j else 0) +
            (∑ a : Fin d.k',
              (if i < j then p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) else 0) * c' a) +
            (∑ a : Fin d.k', ∑ a' : Fin d.k',
              (if i < j then p.quad i j * d.A i a * d.A j a' else 0) * c' a * c' a') := by
          intro i j
          by_cases hij : i < j
          · simp only [if_pos hij, hc_coord i, hc_coord j]
            let X := ∑ a : Fin d.k', d.A i a * c' a
            let Y := ∑ a' : Fin d.k', d.A j a' * c' a'
            have hring : p.quad i j * (c₀ i + X) * (c₀ j + Y) =
                p.quad i j * c₀ i * c₀ j + (p.quad i j * c₀ i * Y + p.quad i j * X * c₀ j) +
                p.quad i j * X * Y := by ring
            have hswap : p.quad i j * c₀ i * Y + p.quad i j * X * c₀ j =
                ∑ a : Fin d.k', p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) * c' a := by
              dsimp [X, Y]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            have hcross : p.quad i j * X * Y =
                ∑ a : Fin d.k', ∑ a' : Fin d.k',
                  p.quad i j * d.A i a * d.A j a' * c' a * c' a' := by
              dsimp [X, Y]
              rw [Finset.mul_sum]
              have hinner : ∀ a' : Fin d.k',
                  (p.quad i j * ∑ a : Fin d.k', d.A i a * c' a) * (d.A j a' * c' a') =
                  ∑ a : Fin d.k', p.quad i j * d.A i a * d.A j a' * c' a * c' a' := by
                intro a'
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => by ring
              simp_rw [hinner]
              exact Finset.sum_comm
            rw [hring, hswap, hcross]
          · simp [hij]
        have hsum_tri : (∑ a : Fin d.k', ∑ a' : Fin d.k', Qraw a a' * c' a * c' a') =
            (∑ a : Fin d.k', Qraw a a * c' a) +
            (∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then (Qraw a a' + Qraw a' a) * c' a * c' a' else 0) := by
          have hsplit : (∑ a : Fin d.k', ∑ a' : Fin d.k', Qraw a a' * c' a * c' a') =
              (∑ a : Fin d.k', ∑ a' : Fin d.k', if a < a' then Qraw a a' * c' a * c' a' else 0) +
              (∑ a : Fin d.k', ∑ a' : Fin d.k', if a = a' then Qraw a a' * c' a * c' a' else 0) +
              (∑ a : Fin d.k', ∑ a' : Fin d.k', if a' < a then Qraw a a' * c' a * c' a' else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rcases lt_trichotomy a a' with h | rfl | h
            · simp [h, ne_of_lt h, not_lt_of_gt h]
            · simp
            · simp [h, ne_of_gt h, not_lt_of_gt h]
          have hdiag : (∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a = a' then Qraw a a' * c' a * c' a' else 0) =
              ∑ a : Fin d.k', Qraw a a * c' a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [mul_assoc, zmod2_self_mul]
          have hrev : (∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a' < a then Qraw a a' * c' a * c' a' else 0) =
              ∑ a : Fin d.k', ∑ a' : Fin d.k',
                if a < a' then Qraw a' a * c' a * c' a' else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
            split_ifs <;> ring
          rw [hsplit, hdiag, hrev]
          have hcomb : (∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then Qraw a a' * c' a * c' a' else 0) +
              (∑ a : Fin d.k', ∑ a' : Fin d.k',
                if a < a' then Qraw a' a * c' a * c' a' else 0) =
              ∑ a : Fin d.k', ∑ a' : Fin d.k',
                if a < a' then (Qraw a a' + Qraw a' a) * c' a * c' a' else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a' _ => ?_
            split_ifs <;> ring
          calc
            (∑ a : Fin d.k', ∑ a' : Fin d.k', if a < a' then Qraw a a' * c' a * c' a' else 0) +
                (∑ a : Fin d.k', Qraw a a * c' a) +
                (∑ a : Fin d.k', ∑ a' : Fin d.k', if a < a' then Qraw a' a * c' a * c' a' else 0)
                = (∑ a : Fin d.k', Qraw a a * c' a) +
                  ((∑ a : Fin d.k', ∑ a' : Fin d.k', if a < a' then Qraw a a' * c' a * c' a' else 0) +
                   (∑ a : Fin d.k', ∑ a' : Fin d.k', if a < a' then Qraw a' a * c' a * c' a' else 0)) := by ring
            _ = _ := by rw [hcomb]
        have hLHS : (E_orig : ZMod 2) = ∑ i : Fin p.k, ∑ j : Fin p.k,
            if i < j then p.quad i j * c i * c j else 0 := by
          dsimp [E_orig]
          push_cast
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        have hRHS : ((constQuad.val + E_linQuad + E_quadOnly : ℕ) : ZMod 2) =
            constQuad + (∑ a : Fin d.k', linFromQuad a * c' a) +
            (∑ a : Fin d.k', ∑ a' : Fin d.k',
              if a < a' then (Qraw a a' + Qraw a' a) * c' a * c' a' else 0) := by
          dsimp [E_linQuad, E_quadOnly]
          push_cast
          simp only [ZMod.natCast_zmod_val]
        rw [hLHS, hRHS]
        simp_rw [hstepQ, Finset.sum_add_distrib]
        have hA1 : (∑ i : Fin p.k, ∑ j : Fin p.k, ∑ a : Fin d.k',
            (if i < j then p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) else 0) * c' a) =
            ∑ a : Fin d.k', (∑ i : Fin p.k, ∑ j : Fin p.k,
              if i < j then p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) else 0) * c' a := by
          symm
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        have hA2 : (∑ i : Fin p.k, ∑ j : Fin p.k, ∑ a : Fin d.k', ∑ a' : Fin d.k',
            (if i < j then p.quad i j * d.A i a * d.A j a' else 0) * c' a * c' a') =
            ∑ a : Fin d.k', ∑ a' : Fin d.k', Qraw a a' * c' a * c' a' := by
          rw [sum4_swap]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          dsimp [Qraw]
          simp only [Finset.sum_mul]
        rw [hA1, hA2, hsum_tri]
        have hlinQ_split : (∑ a : Fin d.k', linFromQuad a * c' a) =
            (∑ a : Fin d.k', Qraw a a * c' a) +
            (∑ a : Fin d.k', (∑ i : Fin p.k, ∑ j : Fin p.k,
              if i < j then p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) else 0) * c' a) := by
          dsimp [linFromQuad]
          simp only [add_mul, Finset.sum_add_distrib]
        rw [hlinQ_split]
        dsimp [constQuad]
        ring
      -- Combine Complex.I and (-1) powers
      let L_rhs : ℕ := ∑ a : Fin d.k', (lin' a).val * (c' a).val
      let Q_rhs : ℕ := ∑ a : Fin d.k', ∑ a' : Fin d.k',
        if a < a' then (quad' a a').val * (c' a).val * (c' a').val else 0
      let Q_fromLin : ℕ := ∑ a : Fin d.k', ∑ a' : Fin d.k',
        if a < a' then (quadFromLin a a').val * (c' a).val * (c' a').val else 0
      have hQ_comb : (Q_rhs : ZMod 2) = ((Q_fromLin + E_quadOnly : ℕ) : ZMod 2) := by
        dsimp [Q_rhs, Q_fromLin, E_quadOnly]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a' _ => ?_
        by_cases ha : a < a'
        · simp only [if_pos ha, ZMod.natCast_zmod_val]
          dsimp [quad']
          ring
        · simp [ha]
      have hI_exact :
          Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) * (-1 : ℂ) ^ E_orig =
          phaseConst * Complex.I ^ L_rhs * (-1 : ℂ) ^ Q_rhs := by
        have hI_zmod4 :
            ((∑ i : Fin p.k, (p.lin i).val * (c i).val + 2 * Q_fromLin : ℕ) : ZMod 4) =
            ((constLin.val + L_rhs + 2 * E_linQuad : ℕ) : ZMod 4) := by
          have hL_rhs : (L_rhs : ZMod 4) =
              (∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4)) + (2 : ZMod 4) * (E_linQuad : ZMod 4) := by
            dsimp [L_rhs, E_linQuad]
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp [lin']
            rw [ZMod.natCast_zmod_val]
            ring
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
            hlin_mod4, hL_rhs]
          have h4Q : (2 : ZMod 4) * (Q_fromLin : ZMod 4) + (2 : ZMod 4) * (Q_fromLin : ZMod 4) = 0 := by
            calc
              (2 : ZMod 4) * (Q_fromLin : ZMod 4) + (2 : ZMod 4) * (Q_fromLin : ZMod 4)
                  = (4 : ZMod 4) * (Q_fromLin : ZMod 4) := by ring
              _ = 0 := by rw [h4_zero, zero_mul]
          have h4E : (2 : ZMod 4) * (E_linQuad : ZMod 4) + (2 : ZMod 4) * (E_linQuad : ZMod 4) = 0 := by
            calc
              (2 : ZMod 4) * (E_linQuad : ZMod 4) + (2 : ZMod 4) * (E_linQuad : ZMod 4)
                  = (4 : ZMod 4) * (E_linQuad : ZMod 4) := by ring
              _ = 0 := by rw [h4_zero, zero_mul]
          dsimp [Q_fromLin] at h4Q ⊢
          calc
            constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) +
                (2 : ZMod 4) * ↑(∑ a : Fin d.k', ∑ a' : Fin d.k',
                  if a < a' then (quadFromLin a a').val * (c' a).val * (c' a').val else 0) +
                (2 : ZMod 4) * ↑(∑ a : Fin d.k', ∑ a' : Fin d.k',
                  if a < a' then (quadFromLin a a').val * (c' a).val * (c' a').val else 0)
                = constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) := by
                  rw [add_assoc _ ((2 : ZMod 4) * _), h4Q, add_zero]
            _ = (constLin.val : ZMod 4) +
                  (∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) + (2 : ZMod 4) * (E_linQuad : ZMod 4)) +
                  (2 : ZMod 4) * (E_linQuad : ZMod 4) := by
                rw [ZMod.natCast_zmod_val]
                calc
                  constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4)
                      = constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) + 0 := (add_zero _).symm
                  _ = constLin + ∑ a : Fin d.k', linFromLin a * ((c' a).val : ZMod 4) +
                        ((2 : ZMod 4) * (E_linQuad : ZMod 4) + (2 : ZMod 4) * (E_linQuad : ZMod 4)) := by rw [h4E]
                  _ = _ := by ring
        have hIpow := complex_I_pow_eq_of_zmod4 hI_zmod4
        have hEpow := neg_one_pow_eq_of_zmod2 hquad_mod2
        have hQpow := neg_one_pow_eq_of_zmod2 hQ_comb
        have h2Q : Complex.I ^ (2 * Q_fromLin) = (-1 : ℂ) ^ Q_fromLin := by
          rw [pow_mul, Complex.I_sq]
        have h2E : Complex.I ^ (2 * E_linQuad) = (-1 : ℂ) ^ E_linQuad := by
          rw [pow_mul, Complex.I_sq]
        have hsq_neg1 : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m => by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [pow_add, pow_add, pow_add, h2Q, h2E] at hIpow
        rw [pow_add, pow_add] at hEpow
        rw [pow_add] at hQpow
        dsimp [phaseConst]
        calc
          Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) * (-1 : ℂ) ^ E_orig
              = Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) *
                  ((-1 : ℂ) ^ Q_fromLin * (-1 : ℂ) ^ Q_fromLin) * (-1 : ℂ) ^ E_orig := by
                rw [hsq_neg1, mul_one]
          _ = (Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) * (-1 : ℂ) ^ Q_fromLin) *
                (-1 : ℂ) ^ Q_fromLin * (-1 : ℂ) ^ E_orig := by ring
          _ = (Complex.I ^ constLin.val * Complex.I ^ L_rhs * (-1 : ℂ) ^ E_linQuad) *
                (-1 : ℂ) ^ Q_fromLin *
                ((-1 : ℂ) ^ constQuad.val * (-1 : ℂ) ^ E_linQuad * (-1 : ℂ) ^ E_quadOnly) := by
                rw [hIpow, hEpow]
          _ = (Complex.I ^ constLin.val * (-1 : ℂ) ^ constQuad.val) * Complex.I ^ L_rhs *
                ((-1 : ℂ) ^ Q_fromLin * (-1 : ℂ) ^ E_quadOnly) *
                ((-1 : ℂ) ^ E_linQuad * (-1 : ℂ) ^ E_linQuad) := by ring
          _ = (Complex.I ^ constLin.val * (-1 : ℂ) ^ constQuad.val) * Complex.I ^ L_rhs *
                (-1 : ℂ) ^ Q_rhs := by rw [hQpow, hsq_neg1, mul_one]
      have hsqrt := inv_sqrt_pow_split 2 (by norm_num) d.hk'_k
      dsimp only [p']
      rw [mul_assoc (p.u * (1 / Real.sqrt ((2 : ℝ) ^ p.k) : ℂ))]
      have h_match :
          p.u * (1 / Real.sqrt ((2 : ℝ) ^ p.k) : ℂ) *
            (Complex.I ^ (∑ i : Fin p.k, (p.lin i).val * (c i).val) * (-1 : ℂ) ^ E_orig) =
          α * (u' * (1 / Real.sqrt ((2 : ℝ) ^ d.k') : ℂ) * Complex.I ^ L_rhs * (-1 : ℂ) ^ Q_rhs) := by
        rw [hI_exact, hsqrt]
        dsimp [α, u']
        ring
      convert h_match using 2
      · congr 1
        apply congrArg ((-1 : ℂ) ^ ·)
        dsimp only [E_orig, c]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      · congr 1
        apply congrArg ((-1 : ℂ) ^ ·)
        dsimp only [Q_rhs, c']
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
    · have hx' : ¬∃ c' : Fin d.k' → ZMod 2, x = p'.shift + p'.M c' := by
        rintro ⟨c', hxc'⟩
        apply hx
        refine ⟨c₀ + d.L c', (d.h_iff x (c₀ + d.L c')).mpr ⟨c', hxc', rfl⟩⟩
      dsimp only [QubitStabParam.toVec]
      rw [dif_neg hx, dif_neg hx']
      ring
  · have hne : ∀ x : Fin m → ZMod 2, ¬∃ c : Fin p.k → ZMod 2, Fin.append x y₀ = p.shift + p.M c := by
      intro x ⟨c, hc⟩
      apply hex₀
      refine ⟨c, ?_⟩
      have hr := congrArg (projRight 2 m r) hc
      rw [projRight_append, map_add] at hr
      exact eq_sub_of_add_eq' hr.symm
    refine ⟨0, ketZero 2 m, ketZero_isQubitStabilizer m, ?_⟩
    ext x
    simp [QubitStabParam.toVec, dif_neg (hne x)]

theorem isQutritStabilizer_proj_suffix : StabClosedUnderSuffixProj IsQutritStabilizer := by
  intro m r σ y₀ hσ
  rcases hσ with ⟨p, rfl⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases hex₀ : ∃ c₀ : Fin p.k → ZMod 3, projRight 3 m r (p.M c₀) = y₀ - projRight 3 m r p.shift
  · rcases hex₀ with ⟨c₀, hc₀⟩
    let d := mkSuffixProjLinear p.M p.hM p.shift y₀ c₀ hc₀
    let const₀ : ZMod 3 :=
      (∑ i : Fin p.k, p.lin i * c₀ i) +
      (∑ i : Fin p.k, ∑ j : Fin p.k, p.quad i j * c₀ i * c₀ j)
    let lin' : Fin d.k' → ZMod 3 := fun a =>
      (∑ i : Fin p.k, p.lin i * d.A i a) +
      (∑ i : Fin p.k, ∑ j : Fin p.k, p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j))
    let quad' : Fin d.k' → Fin d.k' → ZMod 3 := fun a b =>
      ∑ i : Fin p.k, ∑ j : Fin p.k, p.quad i j * d.A i a * d.A j b
    let u' : ℂ := p.u * omega3 ^ const₀.val
    have hu' : ‖u'‖ = 1 := by
      dsimp [u']
      rw [norm_mul, p.hu, norm_pow, norm_omega3, one_pow, mul_one]
    let p' : QutritStabParam m :=
      { k := d.k'
        hk := d.hk'_m
        M := d.M'
        hM := d.hM'
        shift := d.shift'
        u := u'
        hu := hu'
        lin := lin'
        quad := quad' }
    let α : ℂ := (1 / Real.sqrt ((3 : ℝ) ^ (p.k - d.k')) : ℂ)
    refine ⟨α, p'.toVec, ⟨p', rfl⟩, ?_⟩
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : ∃ c : Fin p.k → ZMod 3, Fin.append x y₀ = p.shift + p.M c
    · have hx' : ∃ c' : Fin d.k' → ZMod 3, x = p'.shift + p'.M c' := by
        rcases hx with ⟨c, hc⟩
        rcases (d.h_iff x c).mp hc with ⟨c', hxc', _⟩
        exact ⟨c', hxc'⟩
      dsimp only [QutritStabParam.toVec]
      rw [dif_pos hx, dif_pos hx']
      let c := Classical.choose hx
      let c' := Classical.choose hx'
      have hc_spec : Fin.append x y₀ = p.shift + p.M c := Classical.choose_spec hx
      have hc'_spec : x = d.shift' + d.M' c' := Classical.choose_spec hx'
      have hc_eq : c = c₀ + d.L c' := by
        rcases (d.h_iff x c).mp hc_spec with ⟨c'', hxc'', hcc''⟩
        have h_eq : d.shift' + d.M' c'' = d.shift' + d.M' c' := hxc''.symm.trans hc'_spec
        have hc''_eq : c'' = c' := d.hM' (add_left_cancel h_eq)
        simpa [hc''_eq] using hcc''
      have hc_coord : ∀ i : Fin p.k, c i = c₀ i + ∑ a : Fin d.k', d.A i a * c' a := fun i => by
        rw [hc_eq]
        simp [d.hL_apply]
      have hexp_mod3 :
          (((∑ i : Fin p.k, (p.lin i).val * (c i).val) +
            (∑ i : Fin p.k, ∑ j : Fin p.k, (p.quad i j).val * (c i).val * (c j).val) : ℕ) : ZMod 3) =
          ((const₀.val +
            ((∑ a : Fin d.k', (lin' a).val * (c' a).val) +
             (∑ a : Fin d.k', ∑ b : Fin d.k', (quad' a b).val * (c' a).val * (c' b).val)) : ℕ) : ZMod 3) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        simp_rw [hc_coord]
        have hlin_exp : (∑ i : Fin p.k, p.lin i * (c₀ i + ∑ a : Fin d.k', d.A i a * c' a)) =
            (∑ i : Fin p.k, p.lin i * c₀ i) +
            ∑ a : Fin d.k', (∑ i : Fin p.k, p.lin i * d.A i a) * c' a := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hquad_exp :
            (∑ i : Fin p.k, ∑ j : Fin p.k,
              p.quad i j * (c₀ i + ∑ a : Fin d.k', d.A i a * c' a) *
                (c₀ j + ∑ b : Fin d.k', d.A j b * c' b)) =
            (∑ i : Fin p.k, ∑ j : Fin p.k, p.quad i j * c₀ i * c₀ j) +
            (∑ a : Fin d.k', (∑ i : Fin p.k, ∑ j : Fin p.k,
              p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j)) * c' a) +
            (∑ a : Fin d.k', ∑ b : Fin d.k', quad' a b * c' a * c' b) := by
          have hterm : ∀ i j : Fin p.k,
              p.quad i j * (c₀ i + ∑ a : Fin d.k', d.A i a * c' a) *
                (c₀ j + ∑ b : Fin d.k', d.A j b * c' b) =
              p.quad i j * c₀ i * c₀ j +
              (∑ a : Fin d.k', p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) * c' a) +
              (∑ a : Fin d.k', ∑ b : Fin d.k', p.quad i j * d.A i a * d.A j b * c' a * c' b) := by
            intro i j
            let X := ∑ a : Fin d.k', d.A i a * c' a
            let Y := ∑ b : Fin d.k', d.A j b * c' b
            have hring : p.quad i j * (c₀ i + X) * (c₀ j + Y) =
                p.quad i j * c₀ i * c₀ j + (p.quad i j * c₀ i * Y + p.quad i j * X * c₀ j) +
                p.quad i j * X * Y := by ring
            have h1 : p.quad i j * c₀ i * Y + p.quad i j * X * c₀ j =
                ∑ a : Fin d.k', p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) * c' a := by
              dsimp [X, Y]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            have h2 : p.quad i j * X * Y =
                ∑ a : Fin d.k', ∑ b : Fin d.k', p.quad i j * d.A i a * d.A j b * c' a * c' b := by
              dsimp [X, Y]
              rw [Finset.mul_sum]
              have hinner : ∀ b : Fin d.k',
                  (p.quad i j * ∑ a : Fin d.k', d.A i a * c' a) * (d.A j b * c' b) =
                  ∑ a : Fin d.k', p.quad i j * d.A i a * d.A j b * c' a * c' b := by
                intro b
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => by ring
              simp_rw [hinner]
              exact Finset.sum_comm
            rw [hring, h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib]
          have hlin_swap : (∑ i : Fin p.k, ∑ j : Fin p.k, ∑ a : Fin d.k',
              p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j) * c' a) =
              ∑ a : Fin d.k', (∑ i : Fin p.k, ∑ j : Fin p.k,
                p.quad i j * (c₀ i * d.A j a + d.A i a * c₀ j)) * c' a := by
            symm
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          have hquad_swap : (∑ i : Fin p.k, ∑ j : Fin p.k, ∑ a : Fin d.k', ∑ b : Fin d.k',
              p.quad i j * d.A i a * d.A j b * c' a * c' b) =
              ∑ a : Fin d.k', ∑ b : Fin d.k', quad' a b * c' a * c' b := by
            rw [sum4_swap]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp [quad']
            simp only [Finset.sum_mul]
          rw [hlin_swap, hquad_swap]
        rw [hlin_exp, hquad_exp]
        dsimp [const₀, lin']
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      have homega := omega3_pow_eq_of_zmod3 hexp_mod3
      change p.u * (1 / Real.sqrt ((3 : ℝ) ^ p.k) : ℂ) *
          omega3 ^ ((∑ i : Fin p.k, (p.lin i).val * (c i).val) +
            (∑ i : Fin p.k, ∑ j : Fin p.k, (p.quad i j).val * (c i).val * (c j).val)) =
          α * (u' * (1 / Real.sqrt ((3 : ℝ) ^ d.k') : ℂ) *
            omega3 ^ ((∑ a : Fin d.k', (lin' a).val * (c' a).val) +
              (∑ a : Fin d.k', ∑ b : Fin d.k', (quad' a b).val * (c' a).val * (c' b).val)))
      rw [homega, pow_add]
      have hsqrt := inv_sqrt_pow_split 3 (by norm_num) d.hk'_k
      rw [hsqrt]
      dsimp [α, u']
      ring
    · have hx' : ¬∃ c' : Fin d.k' → ZMod 3, x = p'.shift + p'.M c' := by
        rintro ⟨c', hxc'⟩
        apply hx
        refine ⟨c₀ + d.L c', (d.h_iff x (c₀ + d.L c')).mpr ⟨c', hxc', rfl⟩⟩
      dsimp only [QutritStabParam.toVec]
      rw [dif_neg hx, dif_neg hx']
      ring
  · have hne : ∀ x : Fin m → ZMod 3, ¬∃ c : Fin p.k → ZMod 3, Fin.append x y₀ = p.shift + p.M c := by
      intro x ⟨c, hc⟩
      apply hex₀
      refine ⟨c, ?_⟩
      have hr := congrArg (projRight 3 m r) hc
      rw [projRight_append, map_add] at hr
      exact eq_sub_of_add_eq' hr.symm
    refine ⟨0, ketZero 3 m, ketZero_isQutritStabilizer m, ?_⟩
    ext x
    simp [QutritStabParam.toVec, dif_neg (hne x)]

/-! ## Part 6: Tensor-Power Stabilizer Rank Projection Reduction -/

private lemma isStab_cast {p : ℕ} {IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop}
    {a b : ℕ} (h : a = b) {σ : (Fin b → ZMod p) → ℂ} (hσ : IsStab b σ) :
    IsStab a (fun z => σ (z ∘ Fin.cast h.symm)) := by
  subst h
  exact hσ

private def blockIdx (m k : ℕ) (i : Fin m) (j : Fin k) : Fin (m * k) :=
  ⟨i.1 * k + j.1, by
    have hi : i.1 + 1 ≤ m := i.isLt
    calc
      i.1 * k + j.1 < i.1 * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.1 + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hi⟩

private lemma quditTensorPow_append {p k m r n : ℕ} (hadd : m + r = n)
    (hmul : m * k + r * k = n * k)
    (ψ : (Fin k → ZMod p) → ℂ) (x : Fin (m * k) → ZMod p) (b : Fin k → ZMod p) :
    let y₀ : Fin (r * k) → ZMod p := fun t =>
      if hk : k = 0 then 0 else b ⟨t.1 % k, Nat.mod_lt t.1 (Nat.pos_of_ne_zero hk)⟩
    quditTensorPow ψ n ((Fin.append x y₀) ∘ Fin.cast hmul.symm) =
      (ψ b) ^ r * quditTensorPow ψ m x := by
  intro y₀
  dsimp only [quditTensorPow, Function.comp_apply]
  have heq : (∏ i : Fin n, ψ fun j : Fin k =>
      Fin.append x y₀ (Fin.cast hmul.symm (blockIdx n k i j))) =
      ∏ i : Fin (m + r), ψ fun j : Fin k =>
        Fin.append x y₀ (Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k i j)) := by
    refine Fintype.prod_equiv (finCongr hadd.symm) _ _ fun i => ?_
    rfl
  change (∏ i : Fin n, ψ fun j : Fin k =>
      Fin.append x y₀ (Fin.cast hmul.symm (blockIdx n k i j))) = _
  rw [heq, Fin.prod_univ_add]
  have hL : (∏ i : Fin m, ψ fun j : Fin k =>
      Fin.append x y₀ (Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k (Fin.castAdd r i) j))) =
      ∏ i : Fin m, ψ fun j : Fin k => x (blockIdx m k i j) := by
    refine Finset.prod_congr rfl fun i _ => congrArg ψ (funext fun j => ?_)
    have hfin : Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k (Fin.castAdd r i) j) =
        Fin.castAdd (r * k) (blockIdx m k i j) := Fin.ext rfl
    rw [hfin, Fin.append_left]
  have hR : (∏ i : Fin r, ψ fun j : Fin k =>
      Fin.append x y₀ (Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k (Fin.natAdd m i) j))) = (ψ b) ^ r := by
    have hfac : ∀ i : Fin r,
        (fun j : Fin k => Fin.append x y₀
          (Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k (Fin.natAdd m i) j))) = b := by
      intro i
      ext j
      have hidx : (Fin.natAdd m i).1 * k + j.1 = m * k + (i.1 * k + j.1) := by
        simp [Fin.natAdd]; ring
      have hfin : Fin.cast (Nat.add_mul m r k) (blockIdx (m + r) k (Fin.natAdd m i) j) =
          Fin.natAdd (m * k) (blockIdx r k i j) := Fin.ext hidx
      rw [hfin, Fin.append_right]
      have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      dsimp [y₀, blockIdx]
      rw [dif_neg hk0]
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt j.isLt]
    simp_rw [hfac]
    simp [Finset.prod_const]
  rw [hL, hR, mul_comm]
  rfl

theorem quditTensorPow_proj_decomp {p k : ℕ}
    {IsStab : ∀ n : ℕ, ((Fin n → ZMod p) → ℂ) → Prop}
    (hstab_proj : StabClosedUnderSuffixProj IsStab)
    {ψ : (Fin k → ZMod p) → ℂ}
    (hb : ∃ b : Fin k → ZMod p, ψ b ≠ 0) :
    ∀ n m R : ℕ, m ≤ n →
      HasExactStabDecomp IsStab (n * k) (quditTensorPow ψ n) R →
      HasExactStabDecomp IsStab (m * k) (quditTensorPow ψ m) R := by
  intro n m R hmn ⟨c, σ, hσ, hsum⟩
  rcases hb with ⟨b, hb_ne⟩
  let r := n - m
  have hadd : m + r = n := Nat.add_sub_of_le hmn
  have hmul : m * k + r * k = n * k := by rw [← Nat.add_mul, hadd]
  let y₀ : Fin (r * k) → ZMod p := fun t =>
    if hk : k = 0 then 0 else b ⟨t.1 % k, Nat.mod_lt t.1 (Nat.pos_of_ne_zero hk)⟩
  have hproj_each : ∀ i : Fin R, ∃ (α : ℂ) (τ : (Fin (m * k) → ZMod p) → ℂ),
      IsStab (m * k) τ ∧ (fun x : Fin (m * k) → ZMod p =>
        σ i ((Fin.append x y₀) ∘ Fin.cast hmul.symm)) = α • τ := by
    intro i
    exact hstab_proj (m * k) (r * k) (fun z => σ i (z ∘ Fin.cast hmul.symm)) y₀
      (isStab_cast hmul (hσ i))
  choose α τ hτ_stab hτ_eq using hproj_each
  let C : ℂ := (ψ b) ^ r
  have hC_ne : C ≠ 0 := pow_ne_zero r hb_ne
  refine ⟨fun i => C⁻¹ * c i * α i, τ, hτ_stab, ?_⟩
  ext x
  have h_lhs := quditTensorPow_append hadd hmul ψ x b
  have h_eval := congrFun hsum ((Fin.append x y₀) ∘ Fin.cast hmul.symm)
  rw [h_lhs] at h_eval
  have h_term : ∀ i : Fin R, σ i ((Fin.append x y₀) ∘ Fin.cast hmul.symm) = α i * τ i x :=
    fun i => congrFun (hτ_eq i) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h_eval ⊢
  simp_rw [h_term] at h_eval
  calc
    quditTensorPow ψ m x = C⁻¹ * (C * quditTensorPow ψ m x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
    _ = C⁻¹ * ∑ i : Fin R, c i * (α i * τ i x) := by rw [h_eval]
    _ = ∑ i : Fin R, C⁻¹ * c i * α i * τ i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring

end QuditStabilizerRank
