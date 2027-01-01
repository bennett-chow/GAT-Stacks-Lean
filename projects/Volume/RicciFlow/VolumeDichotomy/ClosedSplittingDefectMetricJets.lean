/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSplittingCoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence

/-! # The metric coefficients in the two splitting defects on a physical time slab -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 650000 in
-- The chart Christoffel estimate elaborates both covariant derivatives of the moving metrics.
/-- Fixed-reference convergence of the actual metrics on a closed slab supplies the
inverse metric and connection coefficients in the gradient and Hessian defects
at every strict interior time. Only the signed coordinate jets still enter. -/
theorem closedLine_defects_on_metric_slab {l h : ℝ} (hl : l < h)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed l h hl.le)) (hS : IsSolutionOn S)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ C : Set M, IsCompact C → ∀ k : ℕ, ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc l h, metricDerivNormSupOn C k (g n t) (S.base.metric t) R < ε)
    {t : ℝ} (ht : t ∈ Ioo l h) (x : M) (f : ℕ → M → ℝ) (u : M → ℝ)
    (hf : ∀ᶠ n in atTop, ContMDiff I 𝓘(ℝ) ∞ (f n)) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hd : ∀ i, Tendsto (fun n => partialDeriv (E := E) i (scalarOnE (I := I) x (f n))
      (extChartAt I x x)) atTop (𝓝 (partialDeriv i (scalarOnE (I := I) x u) (extChartAt I x x))))
    (hdd : ∀ i j, Tendsto (fun n => chartIteratedPartialDeriv (I := I) x (f n) i j
      (extChartAt I x x)) atTop
      (𝓝 (chartIteratedPartialDeriv (I := I) x u i j (extChartAt I x x)))) :
    Tendsto (fun n => |normGradSqFun (g n t) (f n) x - 1|) atTop
        (𝓝 |normGradSqFun (S.base.metric t) u x - 1|) ∧
      Tendsto (fun n => normSq0S (g n t) x 2 (hessTensorAt (g n t) (f n) x))
        atTop (𝓝 (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) u x))) := by
  obtain ⟨c, hlc, hct⟩ := exists_between ht.1
  have hc (C : Set M) (hC : IsCompact C) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c h,
        metricDerivNormSupOn C k (g n t) (S.base.metric t) R < ε := by
    obtain ⟨n, hn⟩ := hconv C hC k ε hε
    exact ⟨n, fun j hj t ht => hn j hj t ⟨hlc.le.trans ht.1, ht.2⟩⟩
  have hz : (t, extChartAt I x x) ∈ Ioo c h ×ˢ (extChartAt I x).target :=
    ⟨⟨hct, ht.2⟩, (extChartAt I x).map_source (mem_extChartAt_source x)⟩
  apply closedLine_splitting_defects_of_spatial_jets (fun n => g n t) (S.base.metric t)
    f u x hf hu _ _ hd hdd
  · intro i j
    have hp := (chartInvGram_locally_uniform_of_metric_convergence S hS hlc (hct.trans ht.2)
      (Subset.rfl : Icc l h ⊆ _) (Subset.rfl : Ioo l h ⊆ _) g R hc x i j).tendsto_at hz
    simpa only [chartInvGramOnE_def, (extChartAt I x).left_inv (mem_extChartAt_source x)] using hp
  · intro i j k
    have hp := (chartChristoffel_locally_uniform_of_metric_convergence S hS hlc (hct.trans ht.2)
      (Subset.rfl : Icc l h ⊆ _) (Subset.rfl : Ioo l h ⊆ _) g R hc x i j k).tendsto_at hz
    exact hp

end RicciFlow.VolumeDichotomy
