/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the volume coefficients in two regular atlases.
-/
import MovingGram
import AtlasMetric

/-! # The volume coefficient under a holomorphic change of atlas

The real differential carries the source tangent basis into the target
tangent space. Its absolute determinant is the squared modulus of the
complex Jacobian, the same factor as in the pluricanonical density.
-/

noncomputable section
open Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff
open private metricGram_det_change from RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

namespace MMPCheck

open private moving_real_derivative from MovingGram

attribute [local instance] ComplexManifold.realIsManifold

variable {F V U : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [TopologicalSpace U] [ChartedSpace F V] [ChartedSpace F U]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- Invertibility of the real differential gives invertibility of the
complex derivative without a separate hypothesis on the inverse. -/
theorem atlas_det_ne_zero (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b) (v : V) :
    LinearMap.det (mfderiv IC IC b v : F →L[ℂ] F).toLinearMap ≠ 0 := by
  let K : F →L[ℂ] F := mfderiv IC IC b v
  have h : Function.Bijective (mfderiv II II b v : F →L[ℝ] F) :=
    (b.mfderivToContinuousLinearEquiv (by simp) v).bijective
  rw [moving_real_derivative b v ((hb v).mdifferentiableAt (by simp))] at h
  let L : F ≃ₗ[ℂ] F := LinearEquiv.ofBijective K.toLinearMap h
  exact L.isUnit_det'.ne_zero

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space V]

/-- The coefficient of the pulled back metric uses the fixed real basis
induced by E. In that basis the volume changes by the absolute real
Jacobian of the atlas map. -/
theorem atlas_gram (E : Module.Basis Iₙ ℂ F) (b : V ≃ₘ⟮II, II⟯ U)
    (hb : ContMDiff IC IC ∞ b) (h : SmoothRiemannianMetric II U) (v : V) :
    kltCoefficient E (Diffeomorph.pullbackMetricCross h b) v =
      kltCoefficient E h (b v) *
        ‖LinearMap.det (mfderiv IC IC b v : F →L[ℂ] F).toLinearMap‖ ^ 2 := by
  let e := complexRealBasis (E := F) E
  let L : F ≃L[ℝ] F := b.mfderivToContinuousLinearEquiv (by simp) v
  let B : Module.Basis (Fin (Module.finrank ℂ F * 2)) ℝ F := e.map L.toLinearEquiv
  let A : F →L[ℝ] F := mfderiv II II b v
  let K : F →L[ℂ] F := mfderiv IC IC b v
  have hA : A = K.restrictScalars ℝ :=
    moving_real_derivative b v ((hb v).mdifferentiableAt (by simp))
  have hdet : |(e.toMatrix B).det| = ‖LinearMap.det K.toLinearMap‖ ^ 2 := by
    have ht : e.toMatrix B = LinearMap.toMatrix e e A.toLinearMap := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    rw [ht, LinearMap.det_toMatrix, hA]
    exact (abs_det_restrictScalars K).trans (Complex.normSq_eq_norm_sq _)
  have hg : MixedTrace.metricGram (Diffeomorph.pullbackMetricCross h b) v e =
      MixedTrace.metricGram h (b v) B := by
    ext i j
    exact Diffeomorph.pullbackMetricCross_inner h b v (e i) (e j)
  change ((Module.finrank ℂ F).factorial : ℝ) *
      Real.sqrt (MixedTrace.metricGram (Diffeomorph.pullbackMetricCross h b) v e).det =
    kltCoefficient E h (b v) * ‖LinearMap.det K.toLinearMap‖ ^ 2
  rw [hg, metricGram_det_change h (b v) e B, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  change ((Module.finrank ℂ F).factorial : ℝ) *
      (|(e.toMatrix B).det| * Real.sqrt (MixedTrace.metricGram h (b v) e).det) =
    kltCoefficient E h (b v) * ‖LinearMap.det K.toLinearMap‖ ^ 2
  rw [hdet, mul_comm (‖LinearMap.det K.toLinearMap‖ ^ 2), ← mul_assoc]
  rfl

end MMPCheck
end
