/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Curvature.ScalarPullback
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling

/-! # The spatial terms of both heat equations on a regular soliton overlap -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N] [T2Space N]

/-- On the actual spatial overlap at a fixed physical age, pullback of the
age-scaled metric transports all three spatial terms of the heat equations.
The solution needs two derivatives at the point, and the potential needs one. -/
theorem physical_heat_terms_under_soliton_slice_homothety
    (g : SmoothRiemannianMetric (𝓡 4) N) (Φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N)
    (a : ℝ) (ha : 0 < a) (u f : N → ℝ) (x : M)
    (hu : ContMDiffAt (𝓡 4) 𝓘(ℝ) 2 u (Φ x)) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f (Φ x)) :
    let h := Diffeomorph.pullbackMetricCross (scaleMetric a ha g) Φ
    laplacian (LeviCivita h) h (u ∘ Φ) x = a⁻¹ * laplacian (LeviCivita g) g u (Φ x) ∧
      h.inner x (gradientFun h (u ∘ Φ) x) (gradientFun h (f ∘ Φ) x) =
        a⁻¹ * g.inner (Φ x) (gradientFun g u (Φ x)) (gradientFun g f (Φ x)) ∧
      metricScalarAt h x = a⁻¹ * metricScalarAt g (Φ x) := by
  intro h
  have lap := laplacian_pullbackCross (scaleMetric a ha g) Φ hu
  have lc : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
  rw [lc,laplacian_scaleMetric a ha (LeviCivita g) g
    ((gradientFun_contMDiffAt_one g hu).mdifferentiableAt (by norm_num))] at lap
  refine ⟨lap,?_,?_⟩
  · let e := Φ.mfderivToContinuousLinearEquiv (by simp) x
    have linear : mfderiv (𝓡 4) (𝓡 4) Φ x = (e : TangentSpace (𝓡 4) x →L[ℝ] _) :=
      (Φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)).symm
    have push : mfderiv (𝓡 4) (𝓡 4) Φ x (gradientFun h (f ∘ Φ) x) =
        gradientFun (scaleMetric a ha g) f (Φ x) := by
      dsimp only [h]
      rw [linear,gradientFun_pullbackCross (scaleMetric a ha g) Φ f x hf]
      exact e.apply_symm_apply _
    rw [inner_gradientFun,mvfderiv_comp_apply x (hu.mdifferentiableAt (by norm_num))
      (Φ.contMDiff.mdifferentiableAt (by simp)),push,gradientFun_scale,map_smul,inner_gradientFun]
    rfl
  · let : NeZero (Module.finrank ℝ V) := ⟨by norm_num [V,finrank_euclideanSpace_fin]⟩
    simpa only [div_eq_mul_inv,mul_comm] using metricScalarAt_pullback_scaleMetricCross g Φ a ha x

end RicciFlow.VolumeDichotomy
