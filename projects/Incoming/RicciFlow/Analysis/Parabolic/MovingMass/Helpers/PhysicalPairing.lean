/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.SmoothCoreMultiplier

/-! SOURCE candidates tying the coefficient to the existing physical cometric. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [T2Space M] [SigmaCompactSpace M] in
/-- The parent's cotangent tensor pairing is the actual musical pairing. -/
theorem covPair_eq_sharp (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x →L[ℝ] ℝ) :
    covPair g x a b = g.inner x (metricSharp g x a.toLinearMap)
      (metricSharp g x b.toLinearMap) := by
  rw [covPair, inner0S_one_eq_cotangent, cotangentInner_eq_sharp,
    cotangentSharp_gen_eq_metricSharp, cotangentSharp_gen_eq_metricSharp,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

/-- Raising the density-weighted coefficient cancels the reference musical map. -/
theorem sharp_covCoefficient (h g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) :
    metricSharp h x (covCoefficient h g x a).toLinearMap =
      density h g x • metricSharp g x a.toLinearMap := by
  change (metricFlatMap h x).symm (density h g x •
    metricFlatMap h x (metricSharp g x a.toLinearMap)) = _
  rw [map_smul, (metricFlatMap h x).symm_apply_apply]

/-- The physical pairing equality fixes both the density and the inverse-metric direction. -/
theorem covCoefficient_pair (h g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x →L[ℝ] ℝ) :
    covPair h x (covCoefficient h g x a) b = density h g x * covPair g x a b := by
  rw [covPair_eq_sharp, covPair_eq_sharp, sharp_covCoefficient]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [inner_metricSharp_right, inner_metricSharp_right]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Positive definiteness is retained even when the fiber is zero dimensional. -/
theorem covPair_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) : 0 ≤ covPair g x a a := by
  rw [covPair_eq_sharp]
  by_cases he : metricSharp g x a.toLinearMap = 0
  · rw [he]
    simp
  · exact (g.pos x _ he).le

/-- Physical coefficient positivity is produced, not an operator-family hypothesis. -/
theorem covCoefficient_positive (h g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x →L[ℝ] ℝ) :
    0 ≤ covPair h x (covCoefficient h g x a) a := by
  rw [covCoefficient_pair]
  exact mul_nonneg (density_positive h g x).le (covPair_nonneg g x a)

/-- Complete physical fiber family follows from the native musical and volume APIs. -/
theorem fiber_source_candidate : FiberContract (I := I) (M := M) := by
  intro h g x
  exact ⟨covCoefficient_inverse h g x, covCoefficient_inverse g h x,
    vecCoefficient_inverse h g x, vecCoefficient_inverse g h x,
    covCoefficient_pair h g x, vecCoefficient_pair h g x⟩
end Pro.MovingMass
