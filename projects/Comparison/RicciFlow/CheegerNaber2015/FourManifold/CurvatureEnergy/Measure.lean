/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Scale invariance of the actual four-dimensional curvature-energy measure -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The critical curvature measure uses the full ambient Riemann tensor. -/
def curvatureEnergy (g : SmoothRiemannianMetric I M) : Measure M :=
  (riemannianVolumeMeasure I M g).withDensity
    (fun x => ENNReal.ofReal (riemannCurvatureNorm g x ^ 2))

theorem curvatureEnergy_apply (g : SmoothRiemannianMetric I M) {S : Set M} (hS : MeasurableSet S) :
    curvatureEnergy g S =
      ∫⁻ x in S, ENNReal.ofReal (riemannCurvatureNorm g x ^ 2) ∂riemannianVolumeMeasure I M g :=
  withDensity_apply _ hS

theorem curvatureEnergy_scaleMetric (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 4)
    (a : ℝ) (ha : 0 < a) : curvatureEnergy (scaleMetric (a^2) (sq_pos_of_pos ha) g) =
      curvatureEnergy g := by
  let G := scaleMetric (a^2) (sq_pos_of_pos ha) g
  let F (x : M) := ENNReal.ofReal (riemannCurvatureNorm g x ^ 2)
  let t := ENNReal.ofReal (a⁻¹^4)
  have h : (fun x => ENNReal.ofReal (riemannCurvatureNorm G x ^ 2)) = t • F := by
    funext x
    change ENNReal.ofReal (riemannCurvatureNorm (scaleMetric (a^2) _ g) x ^ 2) = t*F x
    rw [riemannCurvatureNorm_scaleMetric g a ha,mul_pow,show (a⁻¹^2)^2 = a⁻¹^4 by ring]
    exact ENNReal.ofReal_mul (by positivity)
  have hv := volume_scaleMetric (a^2) (sq_pos_of_pos ha) g
  rw [Real.sqrt_sq ha.le,hn] at hv
  change (riemannianVolumeMeasure I M G).withDensity _ = _
  rw [h,hv,withDensity_smul_measure,withDensity_smul' _ _ ENNReal.ofReal_ne_top,smul_smul]
  have hcancel : ENNReal.ofReal a ^ 4 * t = 1 := by
    rw [← ENNReal.ofReal_pow ha.le,← ENNReal.ofReal_mul (pow_nonneg ha.le _),
      show a^4*a⁻¹^4 = 1 by field_simp,ENNReal.ofReal_one]
  rw [hcancel,one_smul]
  rfl

end DifferentialGeometry.FourManifold
