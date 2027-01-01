/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.MetricComparison
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Integration.ActualPolynomialBallGrowth

/-! # Actual terminal geometry for complete Ricci-flow entropy -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- The actual curvature bound supplies normalized terminal Ricci comparison
and the uniform metric upper bound needed to absorb evolving volume into a weight. -/
theorem complete_entropy_terminal_geometry
    (g : ℝ → SmoothRiemannianMetric I M) {a b B : ℝ}
    (hab : a < b) (hn : 1 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b)) (hc : RiemannianMetricComplete (g b))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    RicciBoundedBelow (g b)
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (Real.sqrt B) ^ 2)) ∧
    (∀ t ∈ Icc a b, ∀ y, ∀ v : TangentSpace I y,
      (g t).inner y v v ≤
        Real.exp ((2 * ((Module.finrank ℝ E : ℝ) - 1) * B) * (b - a)) *
          (g b).inner y v v) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hric (x : M) (v : TangentSpace I x) :
      |ricciTensor (g b) x v v| ≤
        ((Module.finrank ℝ E : ℝ) - 1) * B * (g b).inner x v v := by
    have hv : 0 ≤ (g b).inner x v v := by
      by_cases hz : v = 0
      · simp [hz]
      · exact ((g b).pos x v hz).le
    exact (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
      (g b) x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRm b hbb x) hnR) hv)
  refine ⟨?_, ?_⟩
  · intro x v
    rw [Real.sq_sqrt hB, Nat.cast_sub hn, Nat.cast_one]
    simpa only [neg_mul] using (abs_le.mp (hric x v)).1
  · let R : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
      { base := { metric := g } }
    have hR : IsSolutionOn R := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
    have hh := metric_comparison_and_compact_tubes_of_rmNorm_le R hR hab.le hB
      (Subset.refl _) (Subset.refl _) hRm hbb hc
    intro t ht y v
    have hv : 0 ≤ (g b).inner y v v := by
      by_cases hz : v = 0
      · simp [hz]
      · exact ((g b).pos y v hz).le
    apply (hh.1 t ht b hbb y v).2.trans
    apply mul_le_mul_of_nonneg_right _ hv
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have hhbound := mul_le_mul_of_nonneg_left
      (show b - t ≤ b - a by linarith [ht.1])
      (show 0 ≤ 2 * (((Module.finrank ℝ E : ℝ) - 1) * B) by positivity)
    nlinarith only [hhbound]

end RicciFlow.Analysis.Heat.Evolving
