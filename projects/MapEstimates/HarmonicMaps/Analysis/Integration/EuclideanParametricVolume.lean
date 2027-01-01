/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Euclidean specialization of the orthonormal parametric density

The existing metric change-of-variables engine specializes to the actual
absolute determinant for Euclidean transitions, with no normalizing factor.
-/
noncomputable section
open Manifold
open scoped Manifold RealInnerProductSpace
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The normalized metric density is the absolute determinant of the ordinary
derivative for the Euclidean metric, in every orthonormal basis. -/
theorem orthonormalParamDensity_euclideanMetric_eq_abs_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : E → E) (b : OrthonormalBasis ι ℝ E) (x : E) :
    orthonormalParamDensity (euclideanMetric (E := E)) f b x =
      |(fderiv ℝ f x).det| := by
  let D := (fderiv ℝ f x).toLinearMap
  have hG : (Matrix.of fun i j => (euclideanMetric (E := E)).inner (f x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (b i))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (b j))) =
      Matrix.gram ℝ (fun i => D (b i)) := by
    ext i j
    simp only [mfderiv_eq_fderiv]
    rfl
  change Real.sqrt (Matrix.of fun i j => (euclideanMetric (E := E)).inner (f x)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (b i))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (b j))).det = _
  rw [hG, ← D.normDet_sq_eq_det_gram b]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, LinearMap.normDet_eq_abs_det]
    using Real.sqrt_sq D.normDet_nonneg

end DifferentialGeometry.Integral.Measure
end
