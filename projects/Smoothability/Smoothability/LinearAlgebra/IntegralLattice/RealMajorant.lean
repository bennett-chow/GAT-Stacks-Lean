/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.RealMajorant
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# A real lattice majorizing an indefinite integral lattice

The original lattice embeds discretely and with full span into Euclidean space.
The squared norm majorizes the absolute integral self-pairing and the square of
its covolume is the original discriminant. No integrality of the majorant is
asserted or used.
-/

public section

open Module MeasureTheory
open scoped TensorProduct

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every nondegenerate integral lattice has a discrete full Euclidean majorant
whose covolume squared is its discriminant. -/
theorem exists_real_majorant (L : IntegralLattice V) [L.IsNondegenerate] :
    ∃ φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℤ L)),
      Function.Injective φ ∧ DiscreteTopology (LinearMap.range φ) ∧
      Submodule.span ℝ (Set.range φ) = ⊤ ∧
      (∀ x : L, |(L.integralForm x x : ℝ)| ≤ ‖φ x‖ ^ 2) ∧
      ZLattice.covolume (LinearMap.range φ) ^ 2 = (L.discriminant : ℝ) := by
  classical
  let b := Module.finBasis ℤ L
  let B := L.integralForm.baseChange ℝ
  have hBsym : B.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℝ
      (LinearMap.BilinForm.isSymm_iff.mp L.isSymm_integralForm))
  have hBN : B.Nondegenerate :=
    (TauCeti.nondegenerate_baseChange_iff L.integralForm b).mpr
      ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate)
  have hm := LinearMap.BilinForm.exists_euclidean_majorant B hBsym hBN
  have hn : finrank ℝ (ℝ ⊗[ℤ] L) = finrank ℤ L := Module.finrank_baseChange
  rw [hn] at hm
  obtain ⟨e, hbound, hdet⟩ := hm
  let φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℤ L)) :=
    (e.restrictScalars ℤ).toLinearMap.comp (TensorProduct.mk ℤ ℝ L 1)
  let bE := (b.baseChange ℝ).map e
  have hφ (x : L) : φ x = e (1 ⊗ₜ[ℤ] x) := by rfl
  have hφb (i : Fin (finrank ℤ L)) : φ (b i) = bE i := by
    simp only [hφ, bE, Basis.map_apply, Basis.baseChange_apply]
  have hφinj : Function.Injective φ :=
    e.injective.comp (Module.Flat.tensorProduct_mk_injective ℤ L ℝ)
  have hrange : LinearMap.range φ = Submodule.span ℤ (Set.range bE) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, hφb]
  have hdiscrete : DiscreteTopology (LinearMap.range φ) := by
    rw [hrange]
    infer_instance
  let : DiscreteTopology (LinearMap.range φ) := hdiscrete
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    apply top_unique
    rw [← bE.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, hφb i⟩
  let : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  refine ⟨φ, hφinj, hdiscrete, hspan, ?_, ?_⟩
  · intro x
    simpa only [B, LinearMap.BilinForm.baseChange_tmul, one_mul,
      zsmul_eq_mul, mul_one, hφ] using hbound (1 ⊗ₜ[ℤ] x)
  · let bΛ := b.map (LinearEquiv.ofInjective φ hφinj)
    rw [ZLattice.covolume_sq_eq_det_gram _ bΛ]
    have hbΛ (i : Fin (finrank ℤ L)) : (bΛ i : EuclideanSpace ℝ (Fin (finrank ℤ L))) =
        e ((b.baseChange ℝ) i) := by
      simp only [bΛ, Basis.map_apply, LinearEquiv.ofInjective_apply, hφ, Basis.baseChange_apply]
    simp_rw [hbΛ]
    rw [hdet (b.baseChange ℝ), TauCeti.bilinForm_det_toMatrix_baseChange]
    rw [← L.gramMatrix_eq_toMatrix, ← L.gramDet_def, ← L.determinant_eq_gramDet b]
    simp [discriminant_def, Nat.cast_natAbs]

end TauCeti.IntegralLattice
