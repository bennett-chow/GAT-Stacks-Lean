/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentShrinkerHomothety
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # The actual slice distance of any Gaussian shrinking realization -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Any Gaussian realization gives an isometry of the whole metric slice with Euclidean
space. The Euclidean coordinates are divided by the square root of its soliton constant. -/
theorem ShrinkerSliceRealization.euclidean_isometry_of_gaussian
    {n : ℕ} {X : Type*} [MetricSpace X] (R : ShrinkerSliceRealization (I := 𝓡 n) X)
    (hg : isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin n))
      R.model.metric R.potential R.sigma) :
    Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨hσ,ψ,_,metric,_⟩ := hg
  let a := Real.sqrt R.sigma
  have ha : 0 < a := Real.sqrt_pos.mpr hσ
  let U := EuclideanSpace ℝ (Fin n)
  let f : X ≃ U := (R.identify.symm.trans ψ.toEquiv).trans (Equiv.smulRight (inv_ne_zero ha.ne'))
  refine ⟨{ f with isometry_toFun := Isometry.of_dist_eq ?_ }⟩
  intro x y
  obtain ⟨p,rfl⟩ := R.identify.surjective x
  obtain ⟨q,rfl⟩ := R.identify.surjective y
  have length := riemannianEDistOf_pullbackMetricCross euclideanMetric ψ p q
  rw [metric,edistOf_scale,← R.edist_eq] at length
  have flat : riemannianEDistOf euclideanMetric (ψ p) (ψ q) = edist (ψ p) (ψ q) :=
    (IsRiemannianManifold.out (I := 𝓡 n) (ψ p) (ψ q)).symm
  rw [flat] at length
  have scaled := congrArg ENNReal.toReal length
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at scaled
  change dist (a⁻¹ • ψ (R.identify.symm (R.identify p))) (a⁻¹ • ψ (R.identify.symm (R.identify q)))
    = dist (R.identify p) (R.identify q)
  rw [R.identify.symm_apply_apply,R.identify.symm_apply_apply,dist_smul₀,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← scaled]
  exact inv_mul_cancel_left₀ ha.ne' _

end RicciFlow.VolumeDichotomy
