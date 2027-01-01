/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.Linarith

/-!
# Volume distortion from two-sided norm bounds

Bounds on every vector give the same bounds on the singular values, and
hence dimensional powers bound the norm determinant. Zero-dimensional
sources are included. This is independent of a coordinate chart or map.
-/
noncomputable section
open scoped InnerProductSpace
namespace LinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A singular value is realized as the norm on a unit spectral vector. -/
theorem exists_unit_norm_eq_singularValue (T : E →ₗ[ℝ] F)
    {i : ℕ} (hi : i < Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖T v‖ = T.singularValues i := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let v := b ⟨i, hi⟩
  have hv : ‖v‖ = 1 := b.norm_eq_one _
  refine ⟨v, hv, ?_⟩
  have he := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl ⟨i, hi⟩
  have hin := congrArg (fun z => ⟪z, v⟫_ℝ) he
  change ⟪T.adjoint (T v), v⟫_ℝ =
    ⟪T.isSymmetric_adjoint_comp_self.eigenvalues rfl ⟨i, hi⟩ • v, v⟫_ℝ at hin
  rw [T.adjoint_inner_left, inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hin
  rw [← T.sq_singularValues_of_lt rfl hi] at hin
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hin

/-- Uniform upper and lower vector bounds control the actual volume factor. -/
theorem normDet_bounds_of_norm_bounds (T : E →ₗ[ℝ] F)
    {a b : ℝ} (ha : 0 ≤ a)
    (hlower : ∀ v, a * ‖v‖ ≤ ‖T v‖)
    (hupper : ∀ v, ‖T v‖ ≤ b * ‖v‖) :
    a ^ Module.finrank ℝ E ≤ T.normDet ∧
      T.normDet ≤ b ^ Module.finrank ℝ E := by
  have hs (i : ℕ) (hi : i ∈ Finset.range (Module.finrank ℝ E)) :
      a ≤ T.singularValues i ∧ T.singularValues i ≤ b := by
    obtain ⟨v, hv, hTv⟩ := T.exists_unit_norm_eq_singularValue (Finset.mem_range.mp hi)
    constructor
    · simpa only [hv, mul_one, hTv] using hlower v
    · simpa only [hv, mul_one, hTv] using hupper v
  rw [T.normDet_eq_prod_singularValues]
  constructor
  · calc
      a ^ Module.finrank ℝ E = ∏ _i ∈ Finset.range (Module.finrank ℝ E), a := by simp
      _ ≤ ∏ i ∈ Finset.range (Module.finrank ℝ E), T.singularValues i :=
        Finset.prod_le_prod₀ (fun _ _ => ha) (fun i hi => (hs i hi).1)
  · calc
      (∏ i ∈ Finset.range (Module.finrank ℝ E), T.singularValues i) ≤
          ∏ _i ∈ Finset.range (Module.finrank ℝ E), b :=
        Finset.prod_le_prod₀ (fun i _ => T.singularValues_nonneg i)
          (fun i hi => (hs i hi).2)
      _ = b ^ Module.finrank ℝ E := by simp

end LinearMap
end

/-! # Determinants of operators close to a linear isometry -/
noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An operator error at most `η ≤ 1` bounds the actual absolute determinant
between the corresponding dimensional powers. -/
theorem abs_det_bounds_of_norm_sub_linearIsometryEquiv_le
    (D : E →L[ℝ] E) (A : E ≃ₗᵢ[ℝ] E) {η : ℝ} (hη : η ≤ 1)
    (hD : ‖D - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η) :
    (1 - η) ^ Module.finrank ℝ E ≤ |D.det| ∧
      |D.det| ≤ (1 + η) ^ Module.finrank ℝ E := by
  have hnorm (w : E) : (1 - η) * ‖w‖ ≤ ‖D w‖ ∧
      ‖D w‖ ≤ (1 + η) * ‖w‖ := by
    have he : ‖D w - A w‖ ≤ η * ‖w‖ :=
      ((D - A.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg w))
    have h := abs_le.mp ((abs_norm_sub_norm_le (D w) (A w)).trans he)
    rw [A.norm_map] at h
    constructor <;> nlinarith only [h.1, h.2]
  have h := D.toLinearMap.normDet_bounds_of_norm_bounds (sub_nonneg.mpr hη)
    (fun w => (hnorm w).1) (fun w => (hnorm w).2)
  simpa only [LinearMap.normDet_eq_abs_det] using h

end ContinuousLinearMap
end


noncomputable section
namespace LinearMap

variable {V E F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Relative vector norms bound the actual volume factors of two linear maps
on the same finite-dimensional parameter space. The injective reference case
factors through its actual range; the exponent is the parameter dimension,
not the ambient dimension. -/
theorem normDet_bounds_of_relative_norm_bounds
    (A : V →ₗ[ℝ] E) (B : V →ₗ[ℝ] F)
    {a b : ℝ} (ha : 0 ≤ a)
    (hlower : ∀ v, a * ‖A v‖ ≤ ‖B v‖)
    (hupper : ∀ v, ‖B v‖ ≤ b * ‖A v‖) :
    a ^ Module.finrank ℝ V * A.normDet ≤ B.normDet ∧
      B.normDet ≤ b ^ Module.finrank ℝ V * A.normDet := by
  by_cases hA : Function.Injective A
  · let e : V ≃ₗ[ℝ] A.range := LinearEquiv.ofInjective A hA
    let L : A.range →ₗ[ℝ] F := B.comp e.symm.toLinearMap
    have he (w : A.range) : A (e.symm w) = (w : E) :=
      LinearEquiv.ofInjective_symm_apply A w
    have hlower' (w : A.range) : a * ‖w‖ ≤ ‖L.rangeRestrict w‖ := by
      change a * ‖(w : E)‖ ≤ ‖B (e.symm w)‖
      rw [← he w]
      exact hlower (e.symm w)
    have hupper' (w : A.range) : ‖L.rangeRestrict w‖ ≤ b * ‖w‖ := by
      change ‖B (e.symm w)‖ ≤ b * ‖(w : E)‖
      rw [← he w]
      exact hupper (e.symm w)
    have hb := L.rangeRestrict.normDet_bounds_of_norm_bounds ha hlower' hupper'
    have hdim : Module.finrank ℝ V = Module.finrank ℝ A.range := e.finrank_eq
    have hcodA : A.rangeRestrict.normDet = A.normDet :=
      LinearMap.normDet_codRestrict (LinearMap.mem_range_self A)
    have hcodL : L.rangeRestrict.normDet = L.normDet :=
      LinearMap.normDet_codRestrict (LinearMap.mem_range_self L)
    have hcomp : L.comp A.rangeRestrict = B := by
      ext v
      change B (e.symm (e v)) = B v
      rw [e.symm_apply_apply]
    have hdet : B.normDet = L.normDet * A.normDet := by
      rw [← hcomp, LinearMap.normDet_comp_of_finrank_eq A.rangeRestrict L hdim, hcodA]
    rw [hcodL, ← hdim] at hb
    constructor
    · rw [hdet]
      exact mul_le_mul_of_nonneg_right hb.1 A.normDet_nonneg
    · rw [hdet]
      exact mul_le_mul_of_nonneg_right hb.2 A.normDet_nonneg
  · have hB : ¬Function.Injective B := by
      intro hB
      apply hA
      intro v w hvw
      apply hB
      have he := hupper (v - w)
      rw [A.map_sub, hvw, sub_self, norm_zero, mul_zero] at he
      have hn : B (v - w) = 0 := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
      simpa only [map_sub, sub_eq_zero] using hn
    have hAz : A.normDet = 0 := (A.normDet_eq_zero_tfae.out 6 1).mp hA
    have hBz : B.normDet = 0 := (B.normDet_eq_zero_tfae.out 6 1).mp hB
    rw [hAz, hBz]
    simp

end LinearMap
end
