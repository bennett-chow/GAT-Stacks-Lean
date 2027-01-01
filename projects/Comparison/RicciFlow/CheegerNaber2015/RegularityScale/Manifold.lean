/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Recenter
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Geometry.Comparison.Toponogov.RiemannianDistance

/-!
# The curvature scale of a Riemannian manifold

Definition 1.6 uses the metric contraction of the covariant four-tensor
and the intrinsic open ball. Every smooth point has positive curvature
radius, and the radius bounds the curvature at its center.
-/

noncomputable section
open Set Filter Manifold Bundle
open scoped ENNReal Topology Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Invariant pointwise Hilbert–Schmidt norm of the covariant Riemann tensor. -/
def riemannCurvatureNorm (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 4 (metricRm04At g x))

theorem riemannCurvatureNorm_nonneg (g : SmoothRiemannianMetric I M) (x : M) :
    0 ≤ riemannCurvatureNorm g x := Real.sqrt_nonneg _

theorem continuous_riemannCurvatureNorm [T2Space M]
    (g : SmoothRiemannianMetric I M) : Continuous (riemannCurvatureNorm g) :=
  Real.continuous_sqrt.comp (normSq0S_cont g (metricRm04 g))

/-- Cheeger–Naber's curvature scale with the normalization r ≤ 1. -/
def regularityScale (g : SmoothRiemannianMetric I M) : M → ℝ :=
  RegularityScale.cappedRadius (riemannianEDistOf g) univ (riemannCurvatureNorm g)

theorem regularityScale_nonneg (g : SmoothRiemannianMetric I M) (x : M) :
    0 ≤ regularityScale g x := RegularityScale.cappedRadius_nonneg _ _ _ x

theorem regularityScale_le_one (g : SmoothRiemannianMetric I M) (x : M) :
    regularityScale g x ≤ 1 := RegularityScale.cappedRadius_le_one _ _ _ x

theorem le_regularityScale_iff (g : SmoothRiemannianMetric I M) (x : M) {r : ℝ} (hr : 0 < r) :
    r ≤ regularityScale g x ↔
      r ≤ 1 ∧ ∀ y ∈ riemannianBallOf g x r, riemannCurvatureNorm g y ≤ 1 / r ^ 2 := by
  rw [regularityScale, ← RegularityScale.admissible_iff_le_cappedRadius
    (riemannCurvatureNorm_nonneg g) x hr.le]
  simp only [RegularityScale.Admissible, hr.le, true_and, mem_univ]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]

theorem ofReal_abs_sub_regularityScale_le (g : SmoothRiemannianMetric I M) (x y : M) :
    ENNReal.ofReal |regularityScale g x - regularityScale g y| ≤ riemannianEDistOf g x y :=
  RegularityScale.ofReal_abs_sub_cappedRadius_le (riemannianEDistOf_triangle g)
    (riemannianEDistOf_comm g) (riemannCurvatureNorm_nonneg g) x y

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [T2Space M]

theorem continuous_regularityScale (g : SmoothRiemannianMetric I M) :
    Continuous (regularityScale g) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  exact (RegularityScale.lipschitzWith_cappedRadius univ _
    (riemannCurvatureNorm_nonneg g)).continuous

theorem regularityScale_pos (g : SmoothRiemannianMetric I M) (x : M) :
    0 < regularityScale g x := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let K := riemannCurvatureNorm g
  have hU : {y | K y < K x + 1} ∈ 𝓝 x :=
    (continuous_riemannCurvatureNorm g).continuousAt.eventually_lt_const
      (by linarith : K x < K x + 1)
  obtain ⟨b, hb, hball⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hU
  apply RegularityScale.cappedRadius_pos_of_locally_bounded (b := (b : ℝ)) (C := K x + 1)
    (by exact_mod_cast hb) (by linarith [riemannCurvatureNorm_nonneg g x])
  intro y hy
  refine ⟨mem_univ y, le_of_lt (hball ?_)⟩
  change riemannianEDistOf g x y < (b : ℝ≥0∞)
  simpa only [ENNReal.ofReal_coe_nnreal] using hy

theorem riemannCurvatureNorm_le_inv_sq_regularityScale (g : SmoothRiemannianMetric I M) (x : M) :
    riemannCurvatureNorm g x ≤ 1 / regularityScale g x ^ 2 :=
  RegularityScale.curvature_le_inv_sq_cappedRadius (riemannCurvatureNorm_nonneg g)
    (riemannianEDistOf_self g x) (regularityScale_pos g x)
end

end DifferentialGeometry
