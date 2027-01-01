/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Estimate.QuadraticForm

/-! # Uniform metric comparison on a closed Ricci-flow slab -/
set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- An actual curvature bound gives uniform quadratic and square-root metric
comparison, including both endpoints of the closed slab. -/
theorem IsRicciFlowOn.metric_comparison_on_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a b B : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a ≤ b)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Icc a b, ∀ (x : M) (v : TangentSpace I x),
      ((g a).inner x v v ≤ Real.exp (2 * c) * (g t).inner x v v ∧
        (g t).inner x v v ≤ Real.exp (2 * c) * (g a).inner x v v) ∧
      (Real.sqrt ((g a).inner x v v) ≤ Real.exp c * Real.sqrt ((g t).inner x v v) ∧
        Real.sqrt ((g t).inner x v v) ≤ Real.exp c * Real.sqrt ((g a).inner x v v)) := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab) :=
    { base := { metric := g } }
  let K := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hric : ∀ t ∈ Icc a b, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ K * (g t).inner x v v := by
    intro t ht x v
    exact ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hRm t ht x)
  have hm := metricEquiv_Icc g hg.equation hric
  let c := K * (b - a)
  refine ⟨c, mul_nonneg hK (sub_nonneg.mpr hab), ?_⟩
  intro t ht x v
  have he : 2 * K * (t - a) ≤ 2 * c := by
    dsimp only [c]
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK]
  have hp := hm t ht x v
  have hq₁ : (g a).inner x v v ≤ Real.exp (2 * c) * (g t).inner x v v := by
    have hh := mul_le_mul_of_nonneg_left hp.1 (Real.exp_pos (2 * K * (t - a))).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
      (metric_inner_self_nonneg (g t) x v))
  have hq₂ : (g t).inner x v v ≤ Real.exp (2 * c) * (g a).inner x v v :=
    hp.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
      (metric_inner_self_nonneg (g a) x v))
  have hs {q r : ℝ} (h : q ≤ Real.exp (2 * c) * r) :
      Real.sqrt q ≤ Real.exp c * Real.sqrt r := by
    calc
      Real.sqrt q ≤ Real.sqrt (Real.exp (2 * c) * r) := Real.sqrt_le_sqrt h
      _ = Real.exp c * Real.sqrt r := by
        rw [show Real.exp (2 * c) = (Real.exp c) ^ 2 by
          rw [two_mul, Real.exp_add, pow_two], Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (Real.exp_pos c).le]
  exact ⟨⟨hq₁, hq₂⟩, hs hq₁,
    hs hq₂⟩

end RicciFlow.Geometry.Flow
