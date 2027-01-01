/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.HermitianGramSchmidt
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Hermitian bases with positive complex volume

A unit complex phase preserves the Hermitian Gram matrix and makes the nonzero volume positive
real. Its magnitude is independent of the orthonormal basis, so the normalized changes have
determinant one. Auxiliary norm structures are used only inside an algebraic determinant proof;
no topology or norm is installed on any original bundle fibre.
-/

public section
noncomputable section

open scoped ComplexConjugate
namespace Smoothability
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- The unit complex factor that rotates a nonzero number to its positive magnitude. -/
@[expose] def complexPositivePhase (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

/-- The phase factor has norm one away from zero. -/
theorem complexPositivePhase_norm (z : ℂ) (hz : z ≠ 0) : ‖complexPositivePhase z‖ = 1 := by
  simp [complexPositivePhase, norm_ne_zero_iff.mpr hz]

/-- The phase factor is nonzero away from zero. -/
theorem complexPositivePhase_ne_zero (z : ℂ) (hz : z ≠ 0) : complexPositivePhase z ≠ 0 := by
  intro he
  have hh := complexPositivePhase_norm z hz
  rw [he, norm_zero] at hh
  exact zero_ne_one hh

/-- The phase factor makes a nonzero complex number positive real. -/
theorem complexPositivePhase_mul (z : ℂ) (hz : z ≠ 0) :
    complexPositivePhase z * z = (‖z‖ : ℂ) := by
  unfold complexPositivePhase
  rw [div_mul_eq_mul_div, Complex.conj_mul']
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  field_simp

/-- Keep the first vector and adjust the second by a unit phase to make its volume positive. -/
@[expose] def complexPositiveVolumeBasis (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0)
    (b : Module.Basis (Fin 2) ℂ V) : Module.Basis (Fin 2) ℂ V :=
  b.unitsSMul fun i => if i = 0 then 1 else
    Units.mk0 (complexPositivePhase (η b))
      (complexPositivePhase_ne_zero (η b) ((η.map_basis_ne_zero_iff b).2 hη))

/-- The first basis vector is preserved. -/
theorem complexPositiveVolumeBasis_zero (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0)
    (b : Module.Basis (Fin 2) ℂ V) : complexPositiveVolumeBasis η hη b 0 = b 0 := by
  simp [complexPositiveVolumeBasis, Module.Basis.unitsSMul_apply]

/-- The second basis vector receives exactly the displayed phase factor. -/
theorem complexPositiveVolumeBasis_one (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0)
    (b : Module.Basis (Fin 2) ℂ V) :
    complexPositiveVolumeBasis η hη b 1 = complexPositivePhase (η b) • b 1 := by
  simp [complexPositiveVolumeBasis, Module.Basis.unitsSMul_apply]

/-- The normalized volume is exactly the positive magnitude of the original volume. -/
theorem complexPositiveVolumeBasis_volume (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0)
    (b : Module.Basis (Fin 2) ℂ V) : η (complexPositiveVolumeBasis η hη b) = (‖η b‖ : ℂ) := by
  have he : (complexPositiveVolumeBasis η hη b : Fin 2 → V) =
      fun i => (if i = 0 then 1 else complexPositivePhase (η b)) • b i := by
    funext i
    fin_cases i <;> simp [complexPositiveVolumeBasis_zero, complexPositiveVolumeBasis_one]
  rw [he, η.map_smul_univ]
  simpa using complexPositivePhase_mul (η b) ((η.map_basis_ne_zero_iff b).2 hη)

/-- Phase normalization preserves the identity Hermitian Gram matrix. -/
theorem complexPositiveVolumeBasis_inner (h : InnerProductSpace.Core ℂ V)
    (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0) (b : Module.Basis (Fin 2) ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0) (i j : Fin 2) :
    h.inner (complexPositiveVolumeBasis η hη b i) (complexPositiveVolumeBasis η hη b j) =
      if i = j then 1 else 0 := by
  let := h
  have hn := complexPositivePhase_norm (η b) ((η.map_basis_ne_zero_iff b).2 hη)
  have hu : conj (complexPositivePhase (η b)) * complexPositivePhase (η b) = 1 := by
    rw [Complex.conj_mul', hn]
    norm_num
  fin_cases i <;> fin_cases j
  · simpa [complexPositiveVolumeBasis_zero] using hb 0 0
  · simp [complexPositiveVolumeBasis_zero, complexPositiveVolumeBasis_one,
      InnerProductSpace.Core.inner_smul_right, hb]
  · simp [complexPositiveVolumeBasis_zero, complexPositiveVolumeBasis_one, h.smul_left, hb]
  · simp [complexPositiveVolumeBasis_one, h.smul_left,
      InnerProductSpace.Core.inner_smul_right, hb, hu]

/-- The change of basis between Hermitian orthonormal bases has determinant of norm one. -/
theorem hermitianBasis_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : InnerProductSpace.Core ℂ V) (b c : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h.inner (c i) (c j) = if i = j then 1 else 0) : ‖b.det c‖ = 1 := by
  let := h
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have hb' : Orthonormal ℂ b := orthonormal_iff_ite.mpr hb
  have hc' : Orthonormal ℂ c := orthonormal_iff_ite.mpr hc
  have hh := (b.toOrthonormalBasis hb').det_to_matrix_orthonormalBasis (c.toOrthonormalBasis hc')
  simpa only [Module.Basis.toBasis_toOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis] using hh

/-- Every orthonormal basis gives the same magnitude to an alternating top covector. -/
theorem hermitianBasis_volume_norm_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (h : InnerProductSpace.Core ℂ V)
    (η : V [⋀^ι]→ₗ[ℂ] ℂ) (b c : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h.inner (c i) (c j) = if i = j then 1 else 0) : ‖η b‖ = ‖η c‖ := by
  let := Fintype.ofFinite ι
  have he := congrArg (fun f : V [⋀^ι]→ₗ[ℂ] ℂ => f c) (η.eq_smul_basis_det b)
  change η c = η b * b.det c at he
  rw [he, norm_mul, hermitianBasis_det_norm h b c hb hc, mul_one]

/-- The phase factor depends continuously on a nonzero complex number. -/
theorem continuousAt_complexPositivePhase (z : ℂ) (hz : z ≠ 0) :
    ContinuousAt complexPositivePhase z := by
  apply Complex.continuous_conj.continuousAt.div
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
  change (‖z‖ : ℂ) ≠ 0
  exact_mod_cast norm_ne_zero_iff.mpr hz

/-- Changes between positive-volume orthonormal bases have determinant exactly one. -/
theorem complexPositiveVolumeBasis_det (h : InnerProductSpace.Core ℂ V)
    (η : V [⋀^Fin 2]→ₗ[ℂ] ℂ) (hη : η ≠ 0) (b c : Module.Basis (Fin 2) ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h.inner (c i) (c j) = if i = j then 1 else 0) :
    (complexPositiveVolumeBasis η hη b).det (complexPositiveVolumeBasis η hη c) = 1 := by
  have he := congrArg (fun f : V [⋀^Fin 2]→ₗ[ℂ] ℂ => f (complexPositiveVolumeBasis η hη c))
    (η.eq_smul_basis_det (complexPositiveVolumeBasis η hη b))
  change η (complexPositiveVolumeBasis η hη c) =
    η (complexPositiveVolumeBasis η hη b) *
      (complexPositiveVolumeBasis η hη b).det (complexPositiveVolumeBasis η hη c) at he
  rw [complexPositiveVolumeBasis_volume, complexPositiveVolumeBasis_volume,
    hermitianBasis_volume_norm_eq h η b c hb hc] at he
  have hn : (‖η c‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr ((η.map_basis_ne_zero_iff c).2 hη)
  exact (mul_left_cancel₀ hn) (he.symm.trans (mul_one _).symm)

/-- Hermitian orthonormal coordinates are the inner products with the basis vectors. -/
theorem hermitianBasis_repr {ι : Type*} [Finite ι] [DecidableEq ι]
    (h : InnerProductSpace.Core ℂ V) (b : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0) (v : V) (i : ι) :
    b.repr v i = h.inner (b i) v := by
  let := Fintype.ofFinite ι
  let := h
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have hb' : Orthonormal ℂ b := orthonormal_iff_ite.mpr hb
  have he := ((b.toOrthonormalBasis hb').coe_toBasis_repr_apply v i).trans
    ((b.toOrthonormalBasis hb').repr_apply_apply v i)
  simpa only [Module.Basis.toBasis_toOrthonormalBasis,
    Module.Basis.coe_toOrthonormalBasis] using he

/-- The actual coordinate matrix between Hermitian orthonormal bases is unitary. -/
theorem hermitianBasis_toMatrix_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : InnerProductSpace.Core ℂ V) (b c : Module.Basis ι ℂ V)
    (hb : ∀ i j, h.inner (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, h.inner (c i) (c j) = if i = j then 1 else 0) :
    b.toMatrix c ∈ Matrix.unitaryGroup ι ℂ := by
  let := h
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have hb' : Orthonormal ℂ b := orthonormal_iff_ite.mpr hb
  have hc' : Orthonormal ℂ c := orthonormal_iff_ite.mpr hc
  have he := (b.toOrthonormalBasis hb').toMatrix_orthonormalBasis_mem_unitary
    (c.toOrthonormalBasis hc')
  simpa only [Module.Basis.toBasis_toOrthonormalBasis,
    Module.Basis.coe_toOrthonormalBasis] using he

end Smoothability
