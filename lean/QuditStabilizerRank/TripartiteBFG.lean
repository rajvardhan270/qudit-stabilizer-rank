import QuditStabilizerRank.SymplecticCore
import QuditStabilizerRank.FermatTorricelli
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `[T1]` Unconditional Tripartite BFG Symplectic Decomposition

This module provides a `[T1]` Lean 4 formalization of:
1. The exact tripartite Bravyi–Fattal–Gottesman (BFG) Lagrangian invariants `(m_AB, m_BC, m_CA, g)`
   and entanglement entropies `(S_A, S_B, S_C)` on `V_A × V_B × V_C`, proving unconditionally:
   * `2 ∣ rank(ω_X|_{L_XY})` (`Even`), via `QuditStabilizerRank.SymplecticCore`,
   * `g_AB = g_BC = g_CA = g`,
   * `S_A = n_A - dim(L_A) = m_AB + m_CA + g` (and cyclic permutations),
   * `m_AB + m_BC + m_CA + (3/2) * g = (1/2)(S_A + S_B + S_C) ≤ (1/2)(n_A + n_B + n_C)`.
2. Instantiations for `ZMod 2` (qubits), `ZMod 3` (qutrits), arbitrary `[Fact p.Prime]` `ZMod p`,
   and the concrete standard symplectic space `(Fin n → K) × (Fin n → K)`.
3. Re-exports `QuditStabilizerRank.SymplecticCore` and `QuditStabilizerRank.FermatTorricelli`.
-/

noncomputable section

namespace QuditStabilizerRank

open LinearMap Submodule Module

/-! ## Tripartite Symplectic Linear Algebra and Exact BFG Theorem -/

section TripartiteBFG

abbrev TriSpace (VA VB VC : Type*) := VA × VB × VC

section BasicOps

variable {K : Type*} [Field K]
variable {VA VB VC : Type*}
variable [AddCommGroup VA] [Module K VA]
variable [AddCommGroup VB] [Module K VB]
variable [AddCommGroup VC] [Module K VC]

def inlA : VA →ₗ[K] TriSpace VA VB VC where
  toFun a := (a, 0, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def inlB : VB →ₗ[K] TriSpace VA VB VC where
  toFun b := (0, b, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def inlC : VC →ₗ[K] TriSpace VA VB VC where
  toFun c := (0, 0, c)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def fstA : TriSpace VA VB VC →ₗ[K] VA :=
  LinearMap.fst K VA (VB × VC)

def fstB : TriSpace VA VB VC →ₗ[K] VB :=
  (LinearMap.fst K VB VC).comp (LinearMap.snd K VA (VB × VC))

def fstC : TriSpace VA VB VC →ₗ[K] VC :=
  (LinearMap.snd K VB VC).comp (LinearMap.snd K VA (VB × VC))

@[simp] lemma fstA_apply (x : TriSpace VA VB VC) : fstA (K := K) x = x.1 := rfl
@[simp] lemma fstB_apply (x : TriSpace VA VB VC) : fstB (K := K) x = x.2.1 := rfl
@[simp] lemma fstC_apply (x : TriSpace VA VB VC) : fstC (K := K) x = x.2.2 := rfl

lemma inlA_injective : Function.Injective (inlA (K := K) (VA := VA) (VB := VB) (VC := VC)) :=
  fun _ _ h => (Prod.ext_iff.mp h).1

lemma inlB_injective : Function.Injective (inlB (K := K) (VA := VA) (VB := VB) (VC := VC)) :=
  fun _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1

lemma inlC_injective : Function.Injective (inlC (K := K) (VA := VA) (VB := VB) (VC := VC)) :=
  fun _ _ h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

def subA : Submodule K (TriSpace VA VB VC) := LinearMap.range inlA
def subB : Submodule K (TriSpace VA VB VC) := LinearMap.range inlB
def subC : Submodule K (TriSpace VA VB VC) := LinearMap.range inlC
def subAB : Submodule K (TriSpace VA VB VC) := subA ⊔ subB
def subBC : Submodule K (TriSpace VA VB VC) := subB ⊔ subC
def subCA : Submodule K (TriSpace VA VB VC) := subC ⊔ subA

lemma mem_subA_iff {x : TriSpace VA VB VC} :
    x ∈ subA (K := K) ↔ x.2.1 = 0 ∧ x.2.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; refine ⟨x.1, ?_⟩; exact Prod.ext rfl (Prod.ext h1.symm h2.symm)

lemma mem_subB_iff {x : TriSpace VA VB VC} :
    x ∈ subB (K := K) ↔ x.1 = 0 ∧ x.2.2 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; refine ⟨x.2.1, ?_⟩; exact Prod.ext h1.symm (Prod.ext rfl h2.symm)

lemma mem_subC_iff {x : TriSpace VA VB VC} :
    x ∈ subC (K := K) ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; refine ⟨x.2.2, ?_⟩; exact Prod.ext h1.symm (Prod.ext h2.symm rfl)

lemma mem_subAB_iff {x : TriSpace VA VB VC} :
    x ∈ subAB (K := K) ↔ x.2.2 = 0 := by
  constructor
  · rw [subAB, Submodule.mem_sup]
    rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_subA_iff] at ha; rw [mem_subB_iff] at hb
    simp [ha.2, hb.2]
  · intro h
    refine Submodule.mem_sup.mpr ⟨(x.1, 0, 0), (mem_subA_iff.mpr ⟨rfl, rfl⟩),
      (0, x.2.1, 0), (mem_subB_iff.mpr ⟨rfl, rfl⟩), ?_⟩
    exact Prod.ext (add_zero x.1) (Prod.ext (zero_add x.2.1) (by simpa using h.symm))

lemma mem_subBC_iff {x : TriSpace VA VB VC} :
    x ∈ subBC (K := K) ↔ x.1 = 0 := by
  constructor
  · rw [subBC, Submodule.mem_sup]
    rintro ⟨b, hb, c, hc, rfl⟩
    rw [mem_subB_iff] at hb; rw [mem_subC_iff] at hc
    simp [hb.1, hc.1]
  · intro h
    refine Submodule.mem_sup.mpr ⟨(0, x.2.1, 0), (mem_subB_iff.mpr ⟨rfl, rfl⟩),
      (0, 0, x.2.2), (mem_subC_iff.mpr ⟨rfl, rfl⟩), ?_⟩
    exact Prod.ext (by simpa using h.symm) (Prod.ext (add_zero x.2.1) (zero_add x.2.2))

lemma mem_subCA_iff {x : TriSpace VA VB VC} :
    x ∈ subCA (K := K) ↔ x.2.1 = 0 := by
  constructor
  · rw [subCA, Submodule.mem_sup]
    rintro ⟨c, hc, a, ha, rfl⟩
    rw [mem_subC_iff] at hc; rw [mem_subA_iff] at ha
    simp [hc.2, ha.1]
  · intro h
    refine Submodule.mem_sup.mpr ⟨(0, 0, x.2.2), (mem_subC_iff.mpr ⟨rfl, rfl⟩),
      (x.1, 0, 0), (mem_subA_iff.mpr ⟨rfl, rfl⟩), ?_⟩
    exact Prod.ext (zero_add x.1) (Prod.ext (by simpa using h.symm) (add_zero x.2.2))

lemma subA_le_subAB : subA (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subAB := le_sup_left
lemma subB_le_subAB : subB (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subAB := le_sup_right
lemma subB_le_subBC : subB (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subBC := le_sup_left
lemma subC_le_subBC : subC (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subBC := le_sup_right
lemma subC_le_subCA : subC (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subCA := le_sup_left
lemma subA_le_subCA : subA (K := K) (VA := VA) (VB := VB) (VC := VC) ≤ subCA := le_sup_right

lemma subAB_inf_subBC : subAB (K := K) (VA := VA) (VB := VB) (VC := VC) ⊓ subBC = subB := by
  ext x; simp [mem_subAB_iff, mem_subBC_iff, mem_subB_iff, and_comm]

lemma subBC_inf_subCA : subBC (K := K) (VA := VA) (VB := VB) (VC := VC) ⊓ subCA = subC := by
  ext x; simp [mem_subBC_iff, mem_subCA_iff, mem_subC_iff]

lemma subCA_inf_subAB : subCA (K := K) (VA := VA) (VB := VB) (VC := VC) ⊓ subAB = subA := by
  ext x; simp [mem_subCA_iff, mem_subAB_iff, mem_subA_iff]

lemma disjoint_subA_subB : Disjoint (subA (K := K) (VA := VA) (VB := VB) (VC := VC)) subB := by
  rw [Submodule.disjoint_def]
  intro x hxA hxB
  rw [mem_subA_iff] at hxA; rw [mem_subB_iff] at hxB
  exact Prod.ext hxB.1 (Prod.ext hxA.1 hxA.2)

lemma disjoint_subB_subC : Disjoint (subB (K := K) (VA := VA) (VB := VB) (VC := VC)) subC := by
  rw [Submodule.disjoint_def]
  intro x hxB hxC
  rw [mem_subB_iff] at hxB; rw [mem_subC_iff] at hxC
  exact Prod.ext hxB.1 (Prod.ext hxC.2 hxB.2)

lemma disjoint_subC_subA : Disjoint (subC (K := K) (VA := VA) (VB := VB) (VC := VC)) subA := by
  rw [Submodule.disjoint_def]
  intro x hxC hxA
  rw [mem_subC_iff] at hxC; rw [mem_subA_iff] at hxA
  exact Prod.ext hxC.1 (Prod.ext hxA.1 hxA.2)

/-- Direct-sum symplectic bilinear form `ω = ω_A ⊕ ω_B ⊕ ω_C`. -/
def triOmega (ωA : LinearMap.BilinForm K VA) (ωB : LinearMap.BilinForm K VB)
    (ωC : LinearMap.BilinForm K VC) :
    LinearMap.BilinForm K (TriSpace VA VB VC) :=
  ωA.comp fstA fstA + ωB.comp fstB fstB + ωC.comp fstC fstC

@[simp] lemma triOmega_apply (ωA : LinearMap.BilinForm K VA) (ωB : LinearMap.BilinForm K VB)
    (ωC : LinearMap.BilinForm K VC) (x y : TriSpace VA VB VC) :
    triOmega ωA ωB ωC x y = ωA x.1 y.1 + ωB x.2.1 y.2.1 + ωC x.2.2 y.2.2 := rfl

lemma triOmega_isAlt {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
    {ωC : LinearMap.BilinForm K VC}
    (hA : ωA.IsAlt) (hB : ωB.IsAlt) (hC : ωC.IsAlt) :
    (triOmega ωA ωB ωC).IsAlt := by
  intro x
  simp [triOmega_apply, hA.self_eq_zero, hB.self_eq_zero, hC.self_eq_zero]

lemma triOmega_nondegenerate {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
    {ωC : LinearMap.BilinForm K VC}
    (hA : ωA.Nondegenerate) (hB : ωB.Nondegenerate) (hC : ωC.Nondegenerate) :
    (triOmega ωA ωB ωC).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · ext
    · refine hA.1 x.1 fun a => ?_
      simpa using hx (a, 0, 0)
    · refine hB.1 x.2.1 fun b => ?_
      simpa using hx (0, b, 0)
    · refine hC.1 x.2.2 fun c => ?_
      simpa using hx (0, 0, c)
  · ext
    · refine hA.2 y.1 fun a => ?_
      simpa using hy (a, 0, 0)
    · refine hB.2 y.2.1 fun b => ?_
      simpa using hy (0, b, 0)
    · refine hC.2 y.2.2 fun c => ?_
      simpa using hy (0, 0, c)

lemma orthogonal_sup_eq {B : LinearMap.BilinForm K (TriSpace VA VB VC)}
    (P Q : Submodule K (TriSpace VA VB VC)) :
    B.orthogonal (P ⊔ Q) = B.orthogonal P ⊓ B.orthogonal Q := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro h
    exact ⟨fun p hp => h p ⟨p, hp, 0, Submodule.zero_mem _, add_zero p⟩,
           fun q hq => h q ⟨0, Submodule.zero_mem _, q, hq, zero_add q⟩⟩
  · rintro ⟨hP, hQ⟩ _ ⟨p, hp, q, hq, rfl⟩
    rw [B.add_left, hP p hp, hQ q hq, add_zero]

lemma orthogonal_subA {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
    {ωC : LinearMap.BilinForm K VC} (hA_nd : ωA.Nondegenerate) :
    (triOmega ωA ωB ωC).orthogonal subA = subBC := by
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_subBC_iff]
  constructor
  · intro hy
    exact hA_nd.2 y.1 fun a => by simpa using hy (a, 0, 0) (mem_subA_iff.mpr ⟨rfl, rfl⟩)
  · intro hy x hx
    rw [mem_subA_iff] at hx
    simp [hy, hx.1, hx.2]

lemma orthogonal_subB {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
    {ωC : LinearMap.BilinForm K VC} (hB_nd : ωB.Nondegenerate) :
    (triOmega ωA ωB ωC).orthogonal subB = subCA := by
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_subCA_iff]
  constructor
  · intro hy
    exact hB_nd.2 y.2.1 fun b => by simpa using hy (0, b, 0) (mem_subB_iff.mpr ⟨rfl, rfl⟩)
  · intro hy x hx
    rw [mem_subB_iff] at hx
    simp [hy, hx.1, hx.2]

lemma orthogonal_subC {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
    {ωC : LinearMap.BilinForm K VC} (hC_nd : ωC.Nondegenerate) :
    (triOmega ωA ωB ωC).orthogonal subC = subAB := by
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_subAB_iff]
  constructor
  · intro hy
    exact hC_nd.2 y.2.2 fun c => by simpa using hy (0, 0, c) (mem_subC_iff.mpr ⟨rfl, rfl⟩)
  · intro hy x hx
    rw [mem_subC_iff] at hx
    simp [hy, hx.1, hx.2]

/-- Local isotropic intersection `L_A = L ⊓ subA`. -/
def locA (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subA
def locB (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subB
def locC (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subC

/-- Bipartite intersections `L_AB, L_BC, L_CA`. -/
def bipAB (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subAB
def bipBC (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subBC
def bipCA (L : Submodule K (TriSpace VA VB VC)) : Submodule K (TriSpace VA VB VC) := L ⊓ subCA

/-- Restricted alternating form `ω_A|_{L_AB}`. -/
def omegaAB_A (ωA : LinearMap.BilinForm K VA) (L : Submodule K (TriSpace VA VB VC)) :
    LinearMap.BilinForm K (bipAB (K := K) L) :=
  ωA.comp ((fstA (K := K)).comp (bipAB L).subtype) ((fstA (K := K)).comp (bipAB L).subtype)

/-- Restricted alternating form `ω_B|_{L_BC}`. -/
def omegaBC_B (ωB : LinearMap.BilinForm K VB) (L : Submodule K (TriSpace VA VB VC)) :
    LinearMap.BilinForm K (bipBC (K := K) L) :=
  ωB.comp ((fstB (K := K)).comp (bipBC L).subtype) ((fstB (K := K)).comp (bipBC L).subtype)

/-- Restricted alternating form `ω_C|_{L_CA}`. -/
def omegaCA_C (ωC : LinearMap.BilinForm K VC) (L : Submodule K (TriSpace VA VB VC)) :
    LinearMap.BilinForm K (bipCA (K := K) L) :=
  ωC.comp ((fstC (K := K)).comp (bipCA L).subtype) ((fstC (K := K)).comp (bipCA L).subtype)

lemma omegaAB_A_isAlt (ωA : LinearMap.BilinForm K VA) (hA : ωA.IsAlt)
    (L : Submodule K (TriSpace VA VB VC)) :
    (omegaAB_A ωA L).IsAlt := fun v => hA.self_eq_zero v.1.1

lemma omegaBC_B_isAlt (ωB : LinearMap.BilinForm K VB) (hB : ωB.IsAlt)
    (L : Submodule K (TriSpace VA VB VC)) :
    (omegaBC_B ωB L).IsAlt := fun v => hB.self_eq_zero v.1.2.1

lemma omegaCA_C_isAlt (ωC : LinearMap.BilinForm K VC) (hC : ωC.IsAlt)
    (L : Submodule K (TriSpace VA VB VC)) :
    (omegaCA_C ωC L).IsAlt := fun v => hC.self_eq_zero v.1.2.2

/-- Pairwise EPR counts `(m_AB, m_BC, m_CA)` defined by `rank(ω_X|_{L_XY}) / 2`. -/
def mAB (ωA : LinearMap.BilinForm K VA) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.range (omegaAB_A ωA L)) / 2

def mBC (ωB : LinearMap.BilinForm K VB) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.range (omegaBC_B ωB L)) / 2

def mCA (ωC : LinearMap.BilinForm K VC) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.range (omegaCA_C ωC L)) / 2

/-- Directional GHZ counts `g_AB`, `g_BC`, `g_CA`, and unified symmetric `g`. -/
def gAB (ωA : LinearMap.BilinForm K VA) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.ker (omegaAB_A ωA L)) -
    (Module.finrank K (locA (K := K) L) + Module.finrank K (locB (K := K) L))

def gBC (ωB : LinearMap.BilinForm K VB) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.ker (omegaBC_B ωB L)) -
    (Module.finrank K (locB (K := K) L) + Module.finrank K (locC (K := K) L))

def gCA (ωC : LinearMap.BilinForm K VC) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  Module.finrank K (LinearMap.ker (omegaCA_C ωC L)) -
    (Module.finrank K (locC (K := K) L) + Module.finrank K (locA (K := K) L))

def ghzCount (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  (Module.finrank K ↥(bipAB (K := K) L) + Module.finrank K ↥(bipBC (K := K) L) +
    Module.finrank K ↥(bipCA (K := K) L) -
      Module.finrank K ↥(bipAB (K := K) L ⊔ bipBC (K := K) L ⊔ bipCA (K := K) L)) -
  (Module.finrank K ↥(locA (K := K) L) + Module.finrank K ↥(locB (K := K) L) +
    Module.finrank K ↥(locC (K := K) L))

/-- Bipartite entanglement entropies `S_X = n_X - dim(L_X)`. -/
def entropyA (nA : ℕ) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  nA - Module.finrank K (locA (K := K) L)

def entropyB (nB : ℕ) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  nB - Module.finrank K (locB (K := K) L)

def entropyC (nC : ℕ) (L : Submodule K (TriSpace VA VB VC)) : ℕ :=
  nC - Module.finrank K (locC (K := K) L)

end BasicOps

section MainTheorem

variable {K : Type*} [Field K]
variable {VA VB VC : Type*}
variable [AddCommGroup VA] [Module K VA] [FiniteDimensional K VA]
variable [AddCommGroup VB] [Module K VB] [FiniteDimensional K VB]
variable [AddCommGroup VC] [Module K VC] [FiniteDimensional K VC]

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
lemma finrank_subA : Module.finrank K (subA (K := K) (VA := VA) (VB := VB) (VC := VC)) =
    Module.finrank K VA :=
  LinearMap.finrank_range_of_inj inlA_injective

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
lemma finrank_subB : Module.finrank K (subB (K := K) (VA := VA) (VB := VB) (VC := VC)) =
    Module.finrank K VB :=
  LinearMap.finrank_range_of_inj inlB_injective

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
lemma finrank_subC : Module.finrank K (subC (K := K) (VA := VA) (VB := VB) (VC := VC)) =
    Module.finrank K VC :=
  LinearMap.finrank_range_of_inj inlC_injective

lemma finrank_triSpace : Module.finrank K (TriSpace VA VB VC) =
    Module.finrank K VA + Module.finrank K VB + Module.finrank K VC := by
  dsimp only [TriSpace]
  rw [Module.finrank_prod, Module.finrank_prod]; omega

lemma orthogonal_inf_eq {B : LinearMap.BilinForm K (TriSpace VA VB VC)}
    (hnd : B.Nondegenerate) (hrefl : B.IsRefl) (P Q : Submodule K (TriSpace VA VB VC)) :
    B.orthogonal (P ⊓ Q) = B.orthogonal P ⊔ B.orthogonal Q := by
  have h1 : B.orthogonal (B.orthogonal P ⊔ B.orthogonal Q) = P ⊓ Q := by
    rw [orthogonal_sup_eq, LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl P,
      LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl Q]
  rw [← h1, LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl]

section OrthogDuals

variable {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
  {ωC : LinearMap.BilinForm K VC}
variable (hA_nd : ωA.Nondegenerate) (hB_nd : ωB.Nondegenerate) (hC_nd : ωC.Nondegenerate)
variable (hA_alt : ωA.IsAlt) (hB_alt : ωB.IsAlt) (hC_alt : ωC.IsAlt)

include hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt in
lemma orthogonal_subBC : (triOmega ωA ωB ωC).orthogonal subBC = subA := by
  rw [← orthogonal_subA hA_nd]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (triOmega_nondegenerate hA_nd hB_nd hC_nd)
    (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl subA

include hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt in
lemma orthogonal_subCA : (triOmega ωA ωB ωC).orthogonal subCA = subB := by
  rw [← orthogonal_subB hB_nd]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (triOmega_nondegenerate hA_nd hB_nd hC_nd)
    (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl subB

include hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt in
lemma orthogonal_subAB : (triOmega ωA ωB ωC).orthogonal subAB = subC := by
  rw [← orthogonal_subC hC_nd]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (triOmega_nondegenerate hA_nd hB_nd hC_nd)
    (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl subC

end OrthogDuals

variable {ωA : LinearMap.BilinForm K VA} {ωB : LinearMap.BilinForm K VB}
  {ωC : LinearMap.BilinForm K VC}
variable {nA nB nC : ℕ}
variable (hA_dim : Module.finrank K VA = 2 * nA)
variable (hB_dim : Module.finrank K VB = 2 * nB)
variable (hC_dim : Module.finrank K VC = 2 * nC)
variable (hA_nd : ωA.Nondegenerate) (hB_nd : ωB.Nondegenerate) (hC_nd : ωC.Nondegenerate)
variable (hA_alt : ωA.IsAlt) (hB_alt : ωB.IsAlt) (hC_alt : ωC.IsAlt)
variable {L : Submodule K (TriSpace VA VB VC)}
variable (hIso : L ≤ (triOmega ωA ωB ωC).orthogonal L)
variable (hLag_dim : Module.finrank K L = nA + nB + nC)

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hLag_dim hIso in
lemma orthogonal_L_eq_self : (triOmega ωA ωB ωC).orthogonal L = L := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hdim_orth := LinearMap.BilinForm.finrank_orthogonal hnd L
  have hV := finrank_triSpace (K := K) (VA := VA) (VB := VB) (VC := VC)
  rw [hA_dim, hB_dim, hC_dim] at hV
  have hdim_eq : Module.finrank K ((triOmega ωA ωB ωC).orthogonal L) = Module.finrank K L := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hIso hdim_eq.symm).symm

include hA_alt in
theorem two_dvd_sympRank_AB : 2 ∣ Module.finrank K (LinearMap.range (omegaAB_A ωA L)) :=
  two_dvd_finrank_range_of_isAlt (omegaAB_A ωA L) (omegaAB_A_isAlt ωA hA_alt L)

include hB_alt in
theorem two_dvd_sympRank_BC : 2 ∣ Module.finrank K (LinearMap.range (omegaBC_B ωB L)) :=
  two_dvd_finrank_range_of_isAlt (omegaBC_B ωB L) (omegaBC_B_isAlt ωB hB_alt L)

include hC_alt in
theorem two_dvd_sympRank_CA : 2 ∣ Module.finrank K (LinearMap.range (omegaCA_C ωC L)) :=
  two_dvd_finrank_range_of_isAlt (omegaCA_C ωC L) (omegaCA_C_isAlt ωC hC_alt L)

private lemma finrank_map_eq_of_injOn {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V)
    (hinj : Set.InjOn f S) :
    Module.finrank K (S.map f) = Module.finrank K S := by
  let g : S →ₗ[K] S.map f :=
    { toFun := fun x => ⟨f x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (f.map_smul r x.1) }
  let e : S ≃ₗ[K] S.map f := LinearEquiv.ofBijective g
    ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  exact e.finrank_eq.symm

private lemma finrank_iso_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ω : LinearMap.BilinForm K V} {n : ℕ} (hdim : Module.finrank K V = 2 * n)
    (hnd : ω.Nondegenerate) (P : Submodule K V) (hiso : P ≤ ω.orthogonal P) :
    Module.finrank K P ≤ n := by
  have hle := Submodule.finrank_mono hiso
  have horth := LinearMap.BilinForm.finrank_orthogonal hnd P
  have hleV := Submodule.finrank_le P
  set dP := Module.finrank K P
  set dO := Module.finrank K (ω.orthogonal P)
  omega

omit [FiniteDimensional K VB] [FiniteDimensional K VC] in
include hA_dim hA_nd hIso in
lemma finrank_locA_le : Module.finrank K (locA (K := K) L) ≤ nA := by
  have hinj : Set.InjOn (fstA (K := K) (VA := VA) (VB := VB) (VC := VC)) (locA (K := K) L) := by
    intro x hx y hy hxy
    have hxA := mem_subA_iff.mp (Submodule.mem_inf.mp hx).2
    have hyA := mem_subA_iff.mp (Submodule.mem_inf.mp hy).2
    exact Prod.ext hxy (Prod.ext (by rw [hxA.1, hyA.1]) (by rw [hxA.2, hyA.2]))
  have hP_dim :=
    finrank_map_eq_of_injOn (fstA (K := K) (VA := VA) (VB := VB) (VC := VC)) (locA (K := K) L) hinj
  have hP_iso : (locA (K := K) L).map (fstA (K := K) (VA := VA) (VB := VB) (VC := VC)) ≤
      ωA.orthogonal ((locA (K := K) L).map (fstA (K := K) (VA := VA) (VB := VB) (VC := VC))) := by
    intro _ ha _ ha'
    rw [Submodule.mem_map] at ha ha'
    rcases ha with ⟨x, hx, rfl⟩
    rcases ha' with ⟨x', hx', rfl⟩
    have hxL := (Submodule.mem_inf.mp hx).1
    have hxL' := (Submodule.mem_inf.mp hx').1
    have hxA := mem_subA_iff.mp (Submodule.mem_inf.mp hx).2
    have hxA' := mem_subA_iff.mp (Submodule.mem_inf.mp hx').2
    have h0 := hIso hxL x' hxL'
    simp only [triOmega_apply, hxA.1, hxA.2, hxA'.1, hxA'.2,
      LinearMap.BilinForm.zero_left, add_zero] at h0
    simpa [fstA_apply] using h0
  rw [← hP_dim]
  exact finrank_iso_le hA_dim hA_nd _ hP_iso

omit [FiniteDimensional K VA] [FiniteDimensional K VC] in
include hB_dim hB_nd hIso in
lemma finrank_locB_le : Module.finrank K (locB (K := K) L) ≤ nB := by
  have hinj : Set.InjOn (fstB (K := K) (VA := VA) (VB := VB) (VC := VC)) (locB (K := K) L) := by
    intro x hx y hy hxy
    have hxB := mem_subB_iff.mp (Submodule.mem_inf.mp hx).2
    have hyB := mem_subB_iff.mp (Submodule.mem_inf.mp hy).2
    exact Prod.ext (by rw [hxB.1, hyB.1]) (Prod.ext hxy (by rw [hxB.2, hyB.2]))
  have hP_dim :=
    finrank_map_eq_of_injOn (fstB (K := K) (VA := VA) (VB := VB) (VC := VC)) (locB (K := K) L) hinj
  have hP_iso : (locB (K := K) L).map (fstB (K := K) (VA := VA) (VB := VB) (VC := VC)) ≤
      ωB.orthogonal ((locB (K := K) L).map (fstB (K := K) (VA := VA) (VB := VB) (VC := VC))) := by
    intro _ hb _ hb'
    rw [Submodule.mem_map] at hb hb'
    rcases hb with ⟨x, hx, rfl⟩
    rcases hb' with ⟨x', hx', rfl⟩
    have hxL := (Submodule.mem_inf.mp hx).1
    have hxL' := (Submodule.mem_inf.mp hx').1
    have hxB := mem_subB_iff.mp (Submodule.mem_inf.mp hx).2
    have hxB' := mem_subB_iff.mp (Submodule.mem_inf.mp hx').2
    have h0 := hIso hxL x' hxL'
    simp only [triOmega_apply, hxB.1, hxB.2, hxB'.1, hxB'.2,
      LinearMap.BilinForm.zero_left, zero_add, add_zero] at h0
    simpa [fstB_apply] using h0
  rw [← hP_dim]
  exact finrank_iso_le hB_dim hB_nd _ hP_iso

omit [FiniteDimensional K VA] [FiniteDimensional K VB] in
include hC_dim hC_nd hIso in
lemma finrank_locC_le : Module.finrank K (locC (K := K) L) ≤ nC := by
  have hinj : Set.InjOn (fstC (K := K) (VA := VA) (VB := VB) (VC := VC)) (locC (K := K) L) := by
    intro x hx y hy hxy
    have hxC := mem_subC_iff.mp (Submodule.mem_inf.mp hx).2
    have hyC := mem_subC_iff.mp (Submodule.mem_inf.mp hy).2
    exact Prod.ext (by rw [hxC.1, hyC.1]) (Prod.ext (by rw [hxC.2, hyC.2]) hxy)
  have hP_dim :=
    finrank_map_eq_of_injOn (fstC (K := K) (VA := VA) (VB := VB) (VC := VC)) (locC (K := K) L) hinj
  have hP_iso : (locC (K := K) L).map (fstC (K := K) (VA := VA) (VB := VB) (VC := VC)) ≤
      ωC.orthogonal ((locC (K := K) L).map (fstC (K := K) (VA := VA) (VB := VB) (VC := VC))) := by
    intro _ hc _ hc'
    rw [Submodule.mem_map] at hc hc'
    rcases hc with ⟨x, hx, rfl⟩
    rcases hc' with ⟨x', hx', rfl⟩
    have hxL := (Submodule.mem_inf.mp hx).1
    have hxL' := (Submodule.mem_inf.mp hx').1
    have hxC := mem_subC_iff.mp (Submodule.mem_inf.mp hx).2
    have hxC' := mem_subC_iff.mp (Submodule.mem_inf.mp hx').2
    have h0 := hIso hxL x' hxL'
    simp only [triOmega_apply, hxC.1, hxC.2, hxC'.1, hxC'.2,
      LinearMap.BilinForm.zero_left, zero_add] at h0
    simpa [fstC_apply] using h0
  rw [← hP_dim]
  exact finrank_iso_le hC_dim hC_nd _ hP_iso

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma finrank_bipAB_eq :
    Module.finrank K (bipAB (K := K) L) + nC =
      nA + nB + Module.finrank K (locC (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipAB (K := K) L) = L ⊔ subC := by
    rw [bipAB, orthogonal_inf_eq hnd hrefl L subAB,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subAB hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd (bipAB (K := K) L)
  rw [horth_bip, finrank_triSpace, hA_dim, hB_dim, hC_dim] at h1
  have hleV := Submodule.finrank_le (bipAB (K := K) L)
  rw [finrank_triSpace, hA_dim, hB_dim, hC_dim] at hleV
  have h1sum : Module.finrank K ↥(bipAB (K := K) L) + Module.finrank K ↥(L ⊔ subC) =
      2 * nA + 2 * nB + 2 * nC := by
    rw [h1, add_comm]
    exact Nat.sub_add_cancel hleV
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq L (subC (K := K) (VA := VA) (VB := VB) (VC := VC))
  change Module.finrank K ↥(L ⊔ subC) + Module.finrank K ↥(locC (K := K) L) =
    Module.finrank K L + Module.finrank K (subC (K := K) (VA := VA) (VB := VB) (VC := VC)) at h2
  rw [finrank_subC, hLag_dim, hC_dim] at h2
  set dAB := Module.finrank K ↥(bipAB (K := K) L)
  set dLSC := Module.finrank K ↥(L ⊔ subC)
  set dLC := Module.finrank K ↥(locC (K := K) L)
  omega

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma finrank_bipBC_eq :
    Module.finrank K (bipBC (K := K) L) + nA =
      nB + nC + Module.finrank K (locA (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipBC (K := K) L) = L ⊔ subA := by
    rw [bipBC, orthogonal_inf_eq hnd hrefl L subBC,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subBC hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd (bipBC (K := K) L)
  rw [horth_bip, finrank_triSpace, hA_dim, hB_dim, hC_dim] at h1
  have hleV := Submodule.finrank_le (bipBC (K := K) L)
  rw [finrank_triSpace, hA_dim, hB_dim, hC_dim] at hleV
  have h1sum : Module.finrank K ↥(bipBC (K := K) L) + Module.finrank K ↥(L ⊔ subA) =
      2 * nA + 2 * nB + 2 * nC := by
    rw [h1, add_comm]
    exact Nat.sub_add_cancel hleV
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq L (subA (K := K) (VA := VA) (VB := VB) (VC := VC))
  change Module.finrank K ↥(L ⊔ subA) + Module.finrank K ↥(locA (K := K) L) =
    Module.finrank K L + Module.finrank K (subA (K := K) (VA := VA) (VB := VB) (VC := VC)) at h2
  rw [finrank_subA, hLag_dim, hA_dim] at h2
  set dBC := Module.finrank K ↥(bipBC (K := K) L)
  set dLSA := Module.finrank K ↥(L ⊔ subA)
  set dLA := Module.finrank K ↥(locA (K := K) L)
  omega

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma finrank_bipCA_eq :
    Module.finrank K (bipCA (K := K) L) + nB =
      nC + nA + Module.finrank K (locB (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipCA (K := K) L) = L ⊔ subB := by
    rw [bipCA, orthogonal_inf_eq hnd hrefl L subCA,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subCA hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd (bipCA (K := K) L)
  rw [horth_bip, finrank_triSpace, hA_dim, hB_dim, hC_dim] at h1
  have hleV := Submodule.finrank_le (bipCA (K := K) L)
  rw [finrank_triSpace, hA_dim, hB_dim, hC_dim] at hleV
  have h1sum : Module.finrank K ↥(bipCA (K := K) L) + Module.finrank K ↥(L ⊔ subB) =
      2 * nA + 2 * nB + 2 * nC := by
    rw [h1, add_comm]
    exact Nat.sub_add_cancel hleV
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq L (subB (K := K) (VA := VA) (VB := VB) (VC := VC))
  change Module.finrank K ↥(L ⊔ subB) + Module.finrank K ↥(locB (K := K) L) =
    Module.finrank K L + Module.finrank K (subB (K := K) (VA := VA) (VB := VB) (VC := VC)) at h2
  rw [finrank_subB, hLag_dim, hB_dim] at h2
  set dCA := Module.finrank K ↥(bipCA (K := K) L)
  set dLSB := Module.finrank K ↥(L ⊔ subB)
  set dLB := Module.finrank K ↥(locB (K := K) L)
  omega

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma map_ker_omegaAB_A :
    (LinearMap.ker (omegaAB_A ωA L)).map (bipAB (K := K) L).subtype =
      bipAB (K := K) L ⊓ (bipBC (K := K) L ⊔ bipCA (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipAB (K := K) L) = L ⊔ subC := by
    rw [bipAB, orthogonal_inf_eq hnd hrefl L subAB,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subAB hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  ext u
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.mem_sup]
  constructor
  · rintro ⟨⟨u, hu⟩, hker, rfl⟩
    refine ⟨hu, ?_⟩
    have huL : u ∈ L := (Submodule.mem_inf.mp hu).1
    let uA : TriSpace VA VB VC := (u.1, 0, 0)
    have huA_orth : uA ∈ (triOmega ωA ωB ωC).orthogonal (bipAB (K := K) L) := by
      intro v hv
      have hvker := LinearMap.congr_fun hker ⟨v, hv⟩
      simp only [omegaAB_A, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, fstA_apply, LinearMap.zero_apply] at hvker
      simp only [triOmega_apply, uA, LinearMap.BilinForm.zero_right, add_zero]
      exact hA_alt.isRefl.eq_zero hvker
    rw [horth_bip, Submodule.mem_sup] at huA_orth
    rcases huA_orth with ⟨l, hlL, c, hcC, hulc⟩
    have hce : c.1 = 0 ∧ c.2.1 = 0 := mem_subC_iff.mp hcC
    have hl_eq : l = uA - c := eq_sub_of_add_eq hulc
    have hlCA : l ∈ bipCA (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨hlL, mem_subCA_iff.mpr ?_⟩
      rw [hl_eq]; simp [uA, hce.2]
    have hmBC : u - l ∈ bipBC (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem L huL hlL, mem_subBC_iff.mpr ?_⟩
      rw [hl_eq]; simp [uA, hce.1]
    exact ⟨u - l, hmBC, l, hlCA, sub_add_cancel u l⟩
  · rintro ⟨hu, m, hmBC, l, hlCA, rfl⟩
    refine ⟨⟨m + l, hu⟩, ?_, rfl⟩
    ext ⟨v, hv⟩
    simp only [omegaAB_A, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, fstA_apply, LinearMap.zero_apply]
    have hm1 : m.1 = 0 := mem_subBC_iff.mp (Submodule.mem_inf.mp hmBC).2
    have hlL : l ∈ L := (Submodule.mem_inf.mp hlCA).1
    have hl21 : l.2.1 = 0 := mem_subCA_iff.mp (Submodule.mem_inf.mp hlCA).2
    have hvL : v ∈ L := (Submodule.mem_inf.mp hv).1
    have hv22 : v.2.2 = 0 := mem_subAB_iff.mp (Submodule.mem_inf.mp hv).2
    have h0 := hIso hlL v hvL
    simp only [triOmega_apply, hl21, hv22, LinearMap.BilinForm.zero_left,
      LinearMap.BilinForm.zero_right, add_zero] at h0
    simpa [hm1] using hA_alt.isRefl.eq_zero h0

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma map_ker_omegaBC_B :
    (LinearMap.ker (omegaBC_B ωB L)).map (bipBC (K := K) L).subtype =
      bipBC (K := K) L ⊓ (bipCA (K := K) L ⊔ bipAB (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipBC (K := K) L) = L ⊔ subA := by
    rw [bipBC, orthogonal_inf_eq hnd hrefl L subBC,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subBC hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  ext u
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.mem_sup]
  constructor
  · rintro ⟨⟨u, hu⟩, hker, rfl⟩
    refine ⟨hu, ?_⟩
    have huL : u ∈ L := (Submodule.mem_inf.mp hu).1
    let uB : TriSpace VA VB VC := (0, u.2.1, 0)
    have huB_orth : uB ∈ (triOmega ωA ωB ωC).orthogonal (bipBC (K := K) L) := by
      intro v hv
      have hvker := LinearMap.congr_fun hker ⟨v, hv⟩
      simp only [omegaBC_B, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, fstB_apply, LinearMap.zero_apply] at hvker
      simp only [triOmega_apply, uB, LinearMap.BilinForm.zero_right, zero_add, add_zero]
      exact hB_alt.isRefl.eq_zero hvker
    rw [horth_bip, Submodule.mem_sup] at huB_orth
    rcases huB_orth with ⟨l, hlL, a, haA, hulc⟩
    have hae : a.2.1 = 0 ∧ a.2.2 = 0 := mem_subA_iff.mp haA
    have hl_eq : l = uB - a := eq_sub_of_add_eq hulc
    have hlAB : l ∈ bipAB (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨hlL, mem_subAB_iff.mpr ?_⟩
      rw [hl_eq]; simp [uB, hae.2]
    have hmCA : u - l ∈ bipCA (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem L huL hlL, mem_subCA_iff.mpr ?_⟩
      rw [hl_eq]; simp [uB, hae.1]
    exact ⟨u - l, hmCA, l, hlAB, sub_add_cancel u l⟩
  · rintro ⟨hu, m, hmCA, l, hlAB, rfl⟩
    refine ⟨⟨m + l, hu⟩, ?_, rfl⟩
    ext ⟨v, hv⟩
    simp only [omegaBC_B, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, fstB_apply, LinearMap.zero_apply]
    have hm21 : m.2.1 = 0 := mem_subCA_iff.mp (Submodule.mem_inf.mp hmCA).2
    have hlL : l ∈ L := (Submodule.mem_inf.mp hlAB).1
    have hl22 : l.2.2 = 0 := mem_subAB_iff.mp (Submodule.mem_inf.mp hlAB).2
    have hvL : v ∈ L := (Submodule.mem_inf.mp hv).1
    have hv1 : v.1 = 0 := mem_subBC_iff.mp (Submodule.mem_inf.mp hv).2
    have h0 := hIso hlL v hvL
    simp only [triOmega_apply, hv1, hl22, LinearMap.BilinForm.zero_left,
      LinearMap.BilinForm.zero_right, zero_add, add_zero] at h0
    simpa [hm21] using hB_alt.isRefl.eq_zero h0

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
lemma map_ker_omegaCA_C :
    (LinearMap.ker (omegaCA_C ωC L)).map (bipCA (K := K) L).subtype =
      bipCA (K := K) L ⊓ (bipAB (K := K) L ⊔ bipBC (K := K) L) := by
  have hnd := triOmega_nondegenerate hA_nd hB_nd hC_nd
  have hrefl := (triOmega_isAlt hA_alt hB_alt hC_alt).isRefl
  have horth_bip : (triOmega ωA ωB ωC).orthogonal (bipCA (K := K) L) = L ⊔ subB := by
    rw [bipCA, orthogonal_inf_eq hnd hrefl L subCA,
      orthogonal_L_eq_self hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hIso hLag_dim,
      orthogonal_subCA hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt]
  ext u
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
    Submodule.mem_sup]
  constructor
  · rintro ⟨⟨u, hu⟩, hker, rfl⟩
    refine ⟨hu, ?_⟩
    have huL : u ∈ L := (Submodule.mem_inf.mp hu).1
    let uC : TriSpace VA VB VC := (0, 0, u.2.2)
    have huC_orth : uC ∈ (triOmega ωA ωB ωC).orthogonal (bipCA (K := K) L) := by
      intro v hv
      have hvker := LinearMap.congr_fun hker ⟨v, hv⟩
      simp only [omegaCA_C, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, fstC_apply, LinearMap.zero_apply] at hvker
      simp only [triOmega_apply, uC, LinearMap.BilinForm.zero_right, zero_add]
      exact hC_alt.isRefl.eq_zero hvker
    rw [horth_bip, Submodule.mem_sup] at huC_orth
    rcases huC_orth with ⟨l, hlL, b, hbB, hulc⟩
    have hbe : b.1 = 0 ∧ b.2.2 = 0 := mem_subB_iff.mp hbB
    have hl_eq : l = uC - b := eq_sub_of_add_eq hulc
    have hlBC : l ∈ bipBC (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨hlL, mem_subBC_iff.mpr ?_⟩
      rw [hl_eq]; simp [uC, hbe.1]
    have hmAB : u - l ∈ bipAB (K := K) L := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem L huL hlL, mem_subAB_iff.mpr ?_⟩
      rw [hl_eq]; simp [uC, hbe.2]
    exact ⟨u - l, hmAB, l, hlBC, sub_add_cancel u l⟩
  · rintro ⟨hu, m, hmAB, l, hlBC, rfl⟩
    refine ⟨⟨m + l, hu⟩, ?_, rfl⟩
    ext ⟨v, hv⟩
    simp only [omegaCA_C, LinearMap.BilinForm.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, fstC_apply, LinearMap.zero_apply]
    have hm22 : m.2.2 = 0 := mem_subAB_iff.mp (Submodule.mem_inf.mp hmAB).2
    have hlL : l ∈ L := (Submodule.mem_inf.mp hlBC).1
    have hl1 : l.1 = 0 := mem_subBC_iff.mp (Submodule.mem_inf.mp hlBC).2
    have hvL : v ∈ L := (Submodule.mem_inf.mp hv).1
    have hv21 : v.2.1 = 0 := mem_subCA_iff.mp (Submodule.mem_inf.mp hv).2
    have h0 := hIso hlL v hvL
    simp only [triOmega_apply, hl1, hv21, LinearMap.BilinForm.zero_left,
      LinearMap.BilinForm.zero_right, zero_add] at h0
    simpa [hm22] using hC_alt.isRefl.eq_zero h0

private lemma modular_three_subspaces (P Q R : Submodule K (TriSpace VA VB VC)) :
    Module.finrank K ↥(P ⊔ Q ⊔ R) + Module.finrank K ↥(P ⊓ (Q ⊔ R)) + Module.finrank K ↥(Q ⊓ R) =
      Module.finrank K P + Module.finrank K Q + Module.finrank K R := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (Q ⊔ R)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Q R
  rw [← sup_assoc] at h1
  omega

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
private lemma bipAB_inf_bipBC :
    bipAB (K := K) L ⊓ bipBC (K := K) L = locB (K := K) L := by
  rw [bipAB, bipBC, locB]
  calc
    (L ⊓ subAB) ⊓ (L ⊓ subBC) = L ⊓ (subAB ⊓ subBC) := by
      ext x; simp only [Submodule.mem_inf]; tauto
    _ = L ⊓ subB := by rw [subAB_inf_subBC]

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
private lemma bipBC_inf_bipCA :
    bipBC (K := K) L ⊓ bipCA (K := K) L = locC (K := K) L := by
  rw [bipBC, bipCA, locC]
  calc
    (L ⊓ subBC) ⊓ (L ⊓ subCA) = L ⊓ (subBC ⊓ subCA) := by
      ext x; simp only [Submodule.mem_inf]; tauto
    _ = L ⊓ subC := by rw [subBC_inf_subCA]

omit [FiniteDimensional K VA] [FiniteDimensional K VB] [FiniteDimensional K VC] in
private lemma bipCA_inf_bipAB :
    bipCA (K := K) L ⊓ bipAB (K := K) L = locA (K := K) L := by
  rw [bipCA, bipAB, locA]
  calc
    (L ⊓ subCA) ⊓ (L ⊓ subAB) = L ⊓ (subCA ⊓ subAB) := by
      ext x; simp only [Submodule.mem_inf]; tauto
    _ = L ⊓ subA := by rw [subCA_inf_subAB]

private lemma ghz_arith_helper
    {dP dQ dR dU dA dB dC kAB kBC kCA : ℕ}
    (hm1 : dU + kAB + dC = dP + dQ + dR)
    (hm2 : dU + kBC + dA = dQ + dR + dP)
    (hm3 : dU + kCA + dB = dR + dP + dQ)
    (h1 : dA + dB ≤ kAB) :
    let g := (dP + dQ + dR - dU) - (dA + dB + dC)
    kAB - (dA + dB) = g ∧ kBC - (dB + dC) = g ∧ kCA - (dC + dA) = g ∧
    kAB = dA + dB + g ∧ kBC = dB + dC + g ∧ kCA = dC + dA + g := by
  have hsub1 : dP + dQ + dR - dU = kAB + dC := by omega
  have hsub2 : dP + dQ + dR - dU = kBC + dA := by omega
  have hsub3 : dP + dQ + dR - dU = kCA + dB := by omega
  have hg1 : (dP + dQ + dR - dU) - (dA + dB + dC) = kAB - (dA + dB) := by omega
  have hg2 : (dP + dQ + dR - dU) - (dA + dB + dC) = kBC - (dB + dC) := by omega
  have hg3 : (dP + dQ + dR - dU) - (dA + dB + dC) = kCA - (dC + dA) := by omega
  refine ⟨hg1.symm, hg2.symm, hg3.symm, ?_, ?_, ?_⟩ <;> omega

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
theorem ghz_counts_eq :
    gAB ωA L = ghzCount (K := K) L ∧
    gBC ωB L = ghzCount (K := K) L ∧
    gCA ωC L = ghzCount (K := K) L ∧
    Module.finrank K (LinearMap.ker (omegaAB_A ωA L)) =
      Module.finrank K (locA (K := K) L) + Module.finrank K (locB (K := K) L) + ghzCount (K := K) L ∧
    Module.finrank K (LinearMap.ker (omegaBC_B ωB L)) =
      Module.finrank K (locB (K := K) L) + Module.finrank K (locC (K := K) L) + ghzCount (K := K) L ∧
    Module.finrank K (LinearMap.ker (omegaCA_C ωC L)) =
      Module.finrank K (locC (K := K) L) + Module.finrank K (locA (K := K) L) + ghzCount (K := K) L := by
  set P := bipAB (K := K) L
  set Q := bipBC (K := K) L
  set R := bipCA (K := K) L
  have hkAB : Module.finrank K (LinearMap.ker (omegaAB_A ωA L)) = Module.finrank K ↥(P ⊓ (Q ⊔ R)) := by
    rw [← Submodule.finrank_map_subtype_eq P (LinearMap.ker (omegaAB_A ωA L)),
      map_ker_omegaAB_A hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim]
  have hkBC : Module.finrank K (LinearMap.ker (omegaBC_B ωB L)) = Module.finrank K ↥(Q ⊓ (R ⊔ P)) := by
    rw [← Submodule.finrank_map_subtype_eq Q (LinearMap.ker (omegaBC_B ωB L)),
      map_ker_omegaBC_B hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim]
  have hkCA : Module.finrank K (LinearMap.ker (omegaCA_C ωC L)) = Module.finrank K ↥(R ⊓ (P ⊔ Q)) := by
    rw [← Submodule.finrank_map_subtype_eq R (LinearMap.ker (omegaCA_C ωC L)),
      map_ker_omegaCA_C hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim]
  have hm1 := modular_three_subspaces P Q R
  have hm2 := modular_three_subspaces Q R P
  have hm3 := modular_three_subspaces R P Q
  have hsup12 : P ⊔ Q ⊔ R = Q ⊔ R ⊔ P := by rw [sup_assoc, sup_comm P (Q ⊔ R)]
  have hsup13 : P ⊔ Q ⊔ R = R ⊔ P ⊔ Q := by rw [sup_comm (P ⊔ Q) R, sup_assoc]
  rw [bipBC_inf_bipCA] at hm1
  rw [bipCA_inf_bipAB, ← hsup12] at hm2
  rw [bipAB_inf_bipBC, ← hsup13] at hm3
  have hlocAB_le : locA (K := K) L ⊔ locB (K := K) L ≤ P ⊓ (Q ⊔ R) := by
    refine le_inf (sup_le (inf_le_inf_left L subA_le_subAB) (inf_le_inf_left L subB_le_subAB))
      (sup_le (le_sup_of_le_right (inf_le_inf_left L subA_le_subCA))
        (le_sup_of_le_left (inf_le_inf_left L subB_le_subBC)))
  have hlocBC_le : locB (K := K) L ⊔ locC (K := K) L ≤ Q ⊓ (R ⊔ P) := by
    refine le_inf (sup_le (inf_le_inf_left L subB_le_subBC) (inf_le_inf_left L subC_le_subBC))
      (sup_le (le_sup_of_le_right (inf_le_inf_left L subB_le_subAB))
        (le_sup_of_le_left (inf_le_inf_left L subC_le_subCA)))
  have hlocCA_le : locC (K := K) L ⊔ locA (K := K) L ≤ R ⊓ (P ⊔ Q) := by
    refine le_inf (sup_le (inf_le_inf_left L subC_le_subCA) (inf_le_inf_left L subA_le_subCA))
      (sup_le (le_sup_of_le_right (inf_le_inf_left L subC_le_subBC))
        (le_sup_of_le_left (inf_le_inf_left L subA_le_subAB)))
  have hdAB : Disjoint (locA (K := K) L) (locB (K := K) L) :=
    disjoint_subA_subB.mono inf_le_right inf_le_right
  have hdBC : Disjoint (locB (K := K) L) (locC (K := K) L) :=
    disjoint_subB_subC.mono inf_le_right inf_le_right
  have hdCA : Disjoint (locC (K := K) L) (locA (K := K) L) :=
    disjoint_subC_subA.mono inf_le_right inf_le_right
  have hAB_dim : Module.finrank K ↥(locA (K := K) L ⊔ locB (K := K) L) =
      Module.finrank K (locA (K := K) L) + Module.finrank K (locB (K := K) L) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (locA (K := K) L) (locB (K := K) L)
    rw [hdAB.eq_bot, finrank_bot, add_zero] at this
    exact this
  have hBC_dim : Module.finrank K ↥(locB (K := K) L ⊔ locC (K := K) L) =
      Module.finrank K (locB (K := K) L) + Module.finrank K (locC (K := K) L) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (locB (K := K) L) (locC (K := K) L)
    rw [hdBC.eq_bot, finrank_bot, add_zero] at this
    exact this
  have hCA_dim : Module.finrank K ↥(locC (K := K) L ⊔ locA (K := K) L) =
      Module.finrank K (locC (K := K) L) + Module.finrank K (locA (K := K) L) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (locC (K := K) L) (locA (K := K) L)
    rw [hdCA.eq_bot, finrank_bot, add_zero] at this
    exact this
  have hle_AB : Module.finrank K (locA (K := K) L) + Module.finrank K (locB (K := K) L) ≤
      Module.finrank K ↥(P ⊓ (Q ⊔ R)) := by
    calc
      _ = Module.finrank K ↥(locA (K := K) L ⊔ locB (K := K) L) := hAB_dim.symm
      _ ≤ Module.finrank K ↥(P ⊓ (Q ⊔ R)) := Submodule.finrank_mono hlocAB_le
  have hle_BC : Module.finrank K (locB (K := K) L) + Module.finrank K (locC (K := K) L) ≤
      Module.finrank K ↥(Q ⊓ (R ⊔ P)) := by
    calc
      _ = Module.finrank K ↥(locB (K := K) L ⊔ locC (K := K) L) := hBC_dim.symm
      _ ≤ Module.finrank K ↥(Q ⊓ (R ⊔ P)) := Submodule.finrank_mono hlocBC_le
  have hle_CA : Module.finrank K (locC (K := K) L) + Module.finrank K (locA (K := K) L) ≤
      Module.finrank K ↥(R ⊓ (P ⊔ Q)) := by
    calc
      _ = Module.finrank K ↥(locC (K := K) L ⊔ locA (K := K) L) := hCA_dim.symm
      _ ≤ Module.finrank K ↥(R ⊓ (P ⊔ Q)) := Submodule.finrank_mono hlocCA_le
  rw [← hkAB] at hm1 hle_AB
  rw [← hkBC] at hm2 hle_BC
  rw [← hkCA] at hm3 hle_CA
  set dP := Module.finrank K ↥P
  set dQ := Module.finrank K ↥Q
  set dR := Module.finrank K ↥R
  set dU := Module.finrank K ↥(P ⊔ Q ⊔ R)
  set dA := Module.finrank K ↥(locA (K := K) L)
  set dB := Module.finrank K ↥(locB (K := K) L)
  set dC := Module.finrank K ↥(locC (K := K) L)
  set kAB := Module.finrank K (LinearMap.ker (omegaAB_A ωA L))
  set kBC := Module.finrank K (LinearMap.ker (omegaBC_B ωB L))
  set kCA := Module.finrank K (LinearMap.ker (omegaCA_C ωC L))
  have hg_eq : ghzCount (K := K) L = (dP + dQ + dR - dU) - (dA + dB + dC) := rfl
  have hgAB_eq : gAB ωA L = kAB - (dA + dB) := rfl
  have hgBC_eq : gBC ωB L = kBC - (dB + dC) := rfl
  have hgCA_eq : gCA ωC L = kCA - (dC + dA) := rfl
  rw [hg_eq, hgAB_eq, hgBC_eq, hgCA_eq]
  exact ghz_arith_helper hm1 hm2 hm3 hle_AB

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
theorem entropy_identities :
    entropyA (K := K) nA L = mAB ωA L + mCA ωC L + ghzCount (K := K) L ∧
    entropyB (K := K) nB L = mAB ωA L + mBC ωB L + ghzCount (K := K) L ∧
    entropyC (K := K) nC L = mBC ωB L + mCA ωC L + ghzCount (K := K) L := by
  have hmAB_2 : 2 * mAB ωA L = Module.finrank K (LinearMap.range (omegaAB_A ωA L)) := by
    rw [mAB]; exact Nat.mul_div_cancel' (two_dvd_sympRank_AB hA_alt)
  have hmBC_2 : 2 * mBC ωB L = Module.finrank K (LinearMap.range (omegaBC_B ωB L)) := by
    rw [mBC]; exact Nat.mul_div_cancel' (two_dvd_sympRank_BC hB_alt)
  have hmCA_2 : 2 * mCA ωC L = Module.finrank K (LinearMap.range (omegaCA_C ωC L)) := by
    rw [mCA]; exact Nat.mul_div_cancel' (two_dvd_sympRank_CA hC_alt)
  have hrn_AB := LinearMap.finrank_range_add_finrank_ker (omegaAB_A ωA L)
  have hrn_BC := LinearMap.finrank_range_add_finrank_ker (omegaBC_B ωB L)
  have hrn_CA := LinearMap.finrank_range_add_finrank_ker (omegaCA_C ωC L)
  have hbAB := finrank_bipAB_eq hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have hbBC := finrank_bipBC_eq hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have hbCA := finrank_bipCA_eq hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have ⟨_, _, _, hkAB, hkBC, hkCA⟩ :=
    ghz_counts_eq hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have hla := finrank_locA_le hA_dim hA_nd hIso
  have hlb := finrank_locB_le hB_dim hB_nd hIso
  have hlc := finrank_locC_le hC_dim hC_nd hIso
  dsimp [entropyA, entropyB, entropyC]
  set rAB := Module.finrank K (LinearMap.range (omegaAB_A ωA L))
  set rBC := Module.finrank K (LinearMap.range (omegaBC_B ωB L))
  set rCA := Module.finrank K (LinearMap.range (omegaCA_C ωC L))
  set kAB := Module.finrank K (LinearMap.ker (omegaAB_A ωA L))
  set kBC := Module.finrank K (LinearMap.ker (omegaBC_B ωB L))
  set kCA := Module.finrank K (LinearMap.ker (omegaCA_C ωC L))
  set bAB := Module.finrank K (bipAB (K := K) L)
  set bBC := Module.finrank K (bipBC (K := K) L)
  set bCA := Module.finrank K (bipCA (K := K) L)
  set dA := Module.finrank K (locA (K := K) L)
  set dB := Module.finrank K (locB (K := K) L)
  set dC := Module.finrank K (locC (K := K) L)
  set vAB := mAB ωA L
  set vBC := mBC ωB L
  set vCA := mCA ωC L
  set g := ghzCount (K := K) L
  refine ⟨by omega, by omega, by omega⟩

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
/-- **Exact Tripartite BFG Theorem (Natural Number Form):**
For any Lagrangian subspace `L ≤ V_A × V_B × V_C` with alternating nondegenerate forms
over an arbitrary field `K`,
`2 * (m_AB + m_BC + m_CA) + 3 * g = S_A + S_B + S_C ≤ n_A + n_B + n_C`. -/
theorem tripartite_bfg_bound_nat :
    2 * (mAB ωA L + mBC ωB L + mCA ωC L) + 3 * ghzCount (K := K) L =
      entropyA (K := K) nA L + entropyB (K := K) nB L + entropyC (K := K) nC L ∧
    entropyA (K := K) nA L + entropyB (K := K) nB L + entropyC (K := K) nC L ≤ nA + nB + nC := by
  have ⟨hA, hB, hC⟩ :=
    entropy_identities hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have hla := finrank_locA_le hA_dim hA_nd hIso
  have hlb := finrank_locB_le hB_dim hB_nd hIso
  have hlc := finrank_locC_le hC_dim hC_nd hIso
  dsimp [entropyA, entropyB, entropyC] at hA hB hC ⊢
  set vAB := mAB ωA L
  set vBC := mBC ωB L
  set vCA := mCA ωC L
  set g := ghzCount (K := K) L
  set dA := Module.finrank K (locA (K := K) L)
  set dB := Module.finrank K (locB (K := K) L)
  set dC := Module.finrank K (locC (K := K) L)
  omega

include hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim in
/-- **`[T1]` Exact Tripartite BFG Theorem (Real-Valued Price Coefficient Form):**
`m_AB + m_BC + m_CA + (3/2) g = (1/2)(S_A + S_B + S_C) ≤ (1/2)(n_A + n_B + n_C)`. -/
theorem tripartite_bfg_bound :
    (mAB ωA L : ℝ) + (mBC ωB L : ℝ) + (mCA ωC L : ℝ) + (3 / 2 : ℝ) * (ghzCount (K := K) L : ℝ) =
      ((entropyA (K := K) nA L : ℝ) + (entropyB (K := K) nB L : ℝ) +
        (entropyC (K := K) nC L : ℝ)) / 2 ∧
    ((entropyA (K := K) nA L : ℝ) + (entropyB (K := K) nB L : ℝ) +
      (entropyC (K := K) nC L : ℝ)) / 2 ≤ ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 := by
  obtain ⟨heq, hle⟩ :=
    tripartite_bfg_bound_nat hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt hIso hLag_dim
  have heqR : (2 : ℝ) * ((mAB ωA L : ℝ) + (mBC ωB L : ℝ) + (mCA ωC L : ℝ)) +
      (3 : ℝ) * (ghzCount (K := K) L : ℝ) =
      (entropyA (K := K) nA L : ℝ) + (entropyB (K := K) nB L : ℝ) +
        (entropyC (K := K) nC L : ℝ) := by
    exact_mod_cast heq
  have hleR : (entropyA (K := K) nA L : ℝ) + (entropyB (K := K) nB L : ℝ) +
      (entropyC (K := K) nC L : ℝ) ≤ (nA : ℝ) + (nB : ℝ) + (nC : ℝ) := by
    exact_mod_cast hle
  constructor <;> linarith

end MainTheorem

/-! ## Part 3: Explicit `ZMod 2`, `ZMod 3`, `ZMod p`, and Standard Symplectic Instantiations -/

section ConcreteFields

/-- Standard `2n`-dimensional qudit phase space `(X, Z) ∈ (Fin n → K) × (Fin n → K)`. -/
abbrev StdPhaseSpace (K : Type*) (n : ℕ) := (Fin n → K) × (Fin n → K)

/-- Canonical alternating symplectic form `ω((x₁, z₁), (x₂, z₂)) = ∑ i (x₁ i z₂ i - z₁ i x₂ i)`. -/
def stdSympForm (K : Type*) [Field K] (n : ℕ) : LinearMap.BilinForm K (StdPhaseSpace K n) where
  toFun u := {
    toFun v := ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i)
    map_add' v₁ v₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_add]; ring
    map_smul' c v := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_eq_mul]; ring
  }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    change ∑ i : Fin n, ((u₁.1 i + u₂.1 i) * v.2 i - (u₁.2 i + u₂.2 i) * v.1 i) =
      (∑ i : Fin n, (u₁.1 i * v.2 i - u₁.2 i * v.1 i)) +
      (∑ i : Fin n, (u₂.1 i * v.2 i - u₂.2 i * v.1 i))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' c u := by
    apply LinearMap.ext; intro v
    change ∑ i : Fin n, ((c * u.1 i) * v.2 i - (c * u.2 i) * v.1 i) =
      c * ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma stdSympForm_isAlt (K : Type*) [Field K] (n : ℕ) : (stdSympForm K n).IsAlt := by
  intro u
  change ∑ i : Fin n, (u.1 i * u.2 i - u.2 i * u.1 i) = 0
  have hzero : ∀ i : Fin n, u.1 i * u.2 i - u.2 i * u.1 i = 0 := fun i => by ring
  simp [hzero]

lemma stdSympForm_nondegenerate (K : Type*) [Field K] (n : ℕ) :
    (stdSympForm K n).Nondegenerate := by
  have hLeft : (stdSympForm K n).SeparatingLeft := by
    intro u hu
    ext i
    · have h0 := hu ((0 : Fin n → K), Pi.single i (1 : K))
      change ∑ j : Fin n, (u.1 j * (Pi.single i (1 : K) : Fin n → K) j - u.2 j * 0) = 0 at h0
      simp only [mul_zero, sub_zero, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      exact h0
    · have h0 := hu (Pi.single i (1 : K), (0 : Fin n → K))
      change ∑ j : Fin n, (u.1 j * 0 - u.2 j * (Pi.single i (1 : K) : Fin n → K) j) = 0 at h0
      simp only [mul_zero, zero_sub, Pi.single_apply, mul_ite, mul_one, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_eq_zero] at h0
      exact h0
  exact ⟨hLeft, fun v hv => hLeft v fun w => (stdSympForm_isAlt K n).isRefl.eq_zero (hv w)⟩

lemma finrank_stdPhaseSpace (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (StdPhaseSpace K n) = 2 * n := by
  dsimp only [StdPhaseSpace]
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  omega

/-- `[T1]` Qubit (`K = ZMod 2`) tripartite BFG theorem for arbitrary alternating nondegenerate forms. -/
theorem tripartite_bfg_zmod2 {VA VB VC : Type*}
    [AddCommGroup VA] [Module (ZMod 2) VA] [FiniteDimensional (ZMod 2) VA]
    [AddCommGroup VB] [Module (ZMod 2) VB] [FiniteDimensional (ZMod 2) VB]
    [AddCommGroup VC] [Module (ZMod 2) VC] [FiniteDimensional (ZMod 2) VC]
    {ωA : LinearMap.BilinForm (ZMod 2) VA} {ωB : LinearMap.BilinForm (ZMod 2) VB}
    {ωC : LinearMap.BilinForm (ZMod 2) VC}
    {nA nB nC : ℕ}
    (hA_dim : Module.finrank (ZMod 2) VA = 2 * nA)
    (hB_dim : Module.finrank (ZMod 2) VB = 2 * nB)
    (hC_dim : Module.finrank (ZMod 2) VC = 2 * nC)
    (hA_nd : ωA.Nondegenerate) (hB_nd : ωB.Nondegenerate) (hC_nd : ωC.Nondegenerate)
    (hA_alt : ωA.IsAlt) (hB_alt : ωB.IsAlt) (hC_alt : ωC.IsAlt)
    {L : Submodule (ZMod 2) (TriSpace VA VB VC)}
    (hIso : L ≤ (triOmega ωA ωB ωC).orthogonal L)
    (hLag_dim : Module.finrank (ZMod 2) L = nA + nB + nC) :
    (mAB ωA L : ℝ) + (mBC ωB L : ℝ) + (mCA ωC L : ℝ) + (3 / 2 : ℝ) * (ghzCount L : ℝ) ≤
      ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ⟨h1, h2⟩ := tripartite_bfg_bound hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt
    hIso hLag_dim
  linarith

/-- `[T1]` Qutrit (`K = ZMod 3`) tripartite BFG theorem for arbitrary alternating nondegenerate forms. -/
theorem tripartite_bfg_zmod3 {VA VB VC : Type*}
    [AddCommGroup VA] [Module (ZMod 3) VA] [FiniteDimensional (ZMod 3) VA]
    [AddCommGroup VB] [Module (ZMod 3) VB] [FiniteDimensional (ZMod 3) VB]
    [AddCommGroup VC] [Module (ZMod 3) VC] [FiniteDimensional (ZMod 3) VC]
    {ωA : LinearMap.BilinForm (ZMod 3) VA} {ωB : LinearMap.BilinForm (ZMod 3) VB}
    {ωC : LinearMap.BilinForm (ZMod 3) VC}
    {nA nB nC : ℕ}
    (hA_dim : Module.finrank (ZMod 3) VA = 2 * nA)
    (hB_dim : Module.finrank (ZMod 3) VB = 2 * nB)
    (hC_dim : Module.finrank (ZMod 3) VC = 2 * nC)
    (hA_nd : ωA.Nondegenerate) (hB_nd : ωB.Nondegenerate) (hC_nd : ωC.Nondegenerate)
    (hA_alt : ωA.IsAlt) (hB_alt : ωB.IsAlt) (hC_alt : ωC.IsAlt)
    {L : Submodule (ZMod 3) (TriSpace VA VB VC)}
    (hIso : L ≤ (triOmega ωA ωB ωC).orthogonal L)
    (hLag_dim : Module.finrank (ZMod 3) L = nA + nB + nC) :
    (mAB ωA L : ℝ) + (mBC ωB L : ℝ) + (mCA ωC L : ℝ) + (3 / 2 : ℝ) * (ghzCount L : ℝ) ≤
      ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ⟨h1, h2⟩ := tripartite_bfg_bound hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt
    hIso hLag_dim
  linarith

/-- `[T1]` Prime-qudit (`K = ZMod p`, `[Fact p.Prime]`) tripartite BFG theorem. -/
theorem tripartite_bfg_zmod_prime (p : ℕ) [Fact p.Prime] {VA VB VC : Type*}
    [AddCommGroup VA] [Module (ZMod p) VA] [FiniteDimensional (ZMod p) VA]
    [AddCommGroup VB] [Module (ZMod p) VB] [FiniteDimensional (ZMod p) VB]
    [AddCommGroup VC] [Module (ZMod p) VC] [FiniteDimensional (ZMod p) VC]
    {ωA : LinearMap.BilinForm (ZMod p) VA} {ωB : LinearMap.BilinForm (ZMod p) VB}
    {ωC : LinearMap.BilinForm (ZMod p) VC}
    {nA nB nC : ℕ}
    (hA_dim : Module.finrank (ZMod p) VA = 2 * nA)
    (hB_dim : Module.finrank (ZMod p) VB = 2 * nB)
    (hC_dim : Module.finrank (ZMod p) VC = 2 * nC)
    (hA_nd : ωA.Nondegenerate) (hB_nd : ωB.Nondegenerate) (hC_nd : ωC.Nondegenerate)
    (hA_alt : ωA.IsAlt) (hB_alt : ωB.IsAlt) (hC_alt : ωC.IsAlt)
    {L : Submodule (ZMod p) (TriSpace VA VB VC)}
    (hIso : L ≤ (triOmega ωA ωB ωC).orthogonal L)
    (hLag_dim : Module.finrank (ZMod p) L = nA + nB + nC) :
    (mAB ωA L : ℝ) + (mBC ωB L : ℝ) + (mCA ωC L : ℝ) + (3 / 2 : ℝ) * (ghzCount L : ℝ) ≤
      ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 := by
  have ⟨h1, h2⟩ := tripartite_bfg_bound hA_dim hB_dim hC_dim hA_nd hB_nd hC_nd hA_alt hB_alt hC_alt
    hIso hLag_dim
  linarith

/-- `[T1]` Concrete prime-qudit phase-space specialization on `StdPhaseSpace (ZMod p) n_X`. -/
theorem tripartite_bfg_std_zmod (p : ℕ) [Fact p.Prime] (nA nB nC : ℕ)
    (L : Submodule (ZMod p) (TriSpace (StdPhaseSpace (ZMod p) nA)
      (StdPhaseSpace (ZMod p) nB) (StdPhaseSpace (ZMod p) nC)))
    (hIso : L ≤ (triOmega (stdSympForm (ZMod p) nA) (stdSympForm (ZMod p) nB)
      (stdSympForm (ZMod p) nC)).orthogonal L)
    (hLag_dim : Module.finrank (ZMod p) L = nA + nB + nC) :
    (mAB (stdSympForm (ZMod p) nA) L : ℝ) +
      (mBC (stdSympForm (ZMod p) nB) L : ℝ) +
      (mCA (stdSympForm (ZMod p) nC) L : ℝ) +
      (3 / 2 : ℝ) * (ghzCount L : ℝ) =
        ((entropyA nA L : ℝ) + (entropyB nB L : ℝ) + (entropyC nC L : ℝ)) / 2 ∧
    ((entropyA nA L : ℝ) + (entropyB nB L : ℝ) + (entropyC nC L : ℝ)) / 2 ≤
      ((nA : ℝ) + (nB : ℝ) + (nC : ℝ)) / 2 :=
  tripartite_bfg_bound
    (finrank_stdPhaseSpace (ZMod p) nA)
    (finrank_stdPhaseSpace (ZMod p) nB)
    (finrank_stdPhaseSpace (ZMod p) nC)
    (stdSympForm_nondegenerate (ZMod p) nA)
    (stdSympForm_nondegenerate (ZMod p) nB)
    (stdSympForm_nondegenerate (ZMod p) nC)
    (stdSympForm_isAlt (ZMod p) nA)
    (stdSympForm_isAlt (ZMod p) nB)
    (stdSympForm_isAlt (ZMod p) nC)
    hIso hLag_dim

end ConcreteFields

end TripartiteBFG

end QuditStabilizerRank
