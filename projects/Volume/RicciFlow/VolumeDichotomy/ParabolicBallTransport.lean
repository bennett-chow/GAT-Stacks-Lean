/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Transport of the controlled spatial ball to the positive comparison time

The Appendix A curvature estimate uses the ball at time zero. The compactness
theorem extracts charts using a terminal ball. Local metric distortion and
a first-exit comparison put a uniform terminal ball inside the original one.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

theorem terminal_closedBall_subset_of_local_curvature_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (x : M) {h c K : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hK : 0 ≤ K)
    (hcar : Icc 0 h ⊆ D.carrier) (hreg : Ioo 0 h ⊆ D.regular)
    (hRm : ∀ t ∈ Icc 0 h, ∀ y ∈ riemannianBallOf (S.base.metric 0) x c,
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ K) :
    riemannianClosedBallOf (S.base.metric h) x
        (Real.exp (-((Module.finrank ℝ E : ℝ)^2 * K * h)) * (c / 4)) ⊆
      riemannianBallOf (S.base.metric 0) x c := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let d := Real.exp (-((Module.finrank ℝ E : ℝ)^2 * K * h))
  have hd : 0 < d := Real.exp_pos _
  have hhalf : 0 < c / 2 := by positivity
  have hmetric (y : M) (hy : riemannianEDistOf (S.base.metric 0) x y ≤ ENNReal.ofReal (c/2))
      (v : TangentSpace I y) :
      d^2 * (S.base.metric 0).inner y v v ≤ (S.base.metric h).inner y v v := by
    have hball : y ∈ riemannianBallOf (S.base.metric 0) x c :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (by linarith))
    have hsq (t : ℝ) (ht : t ∈ Icc 0 h) :
        Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K ^ 2 :=
      ((Real.sqrt_le_iff).mp (hRm t ht y hball)).2
    have hcmp := (metric_inner_exp_bounds_of_curvature_bound S hS hcar hreg y hsq
      (show h ∈ Icc 0 h from ⟨hh, le_rfl⟩) (show 0 ∈ Icc 0 h from ⟨le_rfl, hh⟩) v).1
    rw [Real.sqrt_sq hK, sub_zero, abs_of_nonneg hh] at hcmp
    convert hcmp using 2
    dsimp [d]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  intro y hy
  change riemannianEDistOf (S.base.metric h) x y ≤ ENNReal.ofReal (d * (c/4)) at hy
  have hlt : riemannianEDistOf (S.base.metric h) x y < ENNReal.ofReal (d * (c/2)) :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hd hhalf)).mpr (by nlinarith))
  have he := Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
    (S.base.metric 0) (S.base.metric h) x y hd hmetric hlt
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc).mpr
    ((div_lt_iff₀ hd).mpr (by nlinarith)))

end RicciFlow.VolumeDichotomy
