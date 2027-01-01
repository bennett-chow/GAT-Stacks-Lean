/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceGradientWindow
import RicciFlow.Analysis.Parabolic.Hamilton.HeatHessianWindow
import RicciFlow.Analysis.Heat.Evolving.CanonicalDistanceGradient

/-! # Uniform Hessian square control for the canonical distance heat window -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Analysis.Parabolic
open RicciFlow.Geometry.Flow
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff NNReal Topology
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open Pseudolocality
universe v
variable {E H : Type*} {M : Type v}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {a b B : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The same canonical unbounded distance average has a uniform actual
Hessian-square bound over a fixed positive-time window below the final time, produced from its
actual gradient bound, Bochner energy, scalar Hessian subsolution and geometric mean value. -/
theorem canonical_complete_distance_heat_hessian_on_interior_window
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {δ : ℝ} (hδ : 0 < δ) (hδb : a + δ ≤ b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D) :
    let F := fun y => (riemannianEDistOf (g b) p y).toReal
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ico (a + δ) b, ∀ x,
      chartHessFrobeniusSq (g τ) (compactDataEvolution g K a F τ) x ≤ C := by
  have hab : a < b := lt_of_lt_of_le (by linarith) hδb
  let F := fun y => (riemannianEDistOf (g b) p y).toReal
  obtain ⟨hreg, heq⟩ := canonical_complete_distance_heat_regularity p g K hab hn hflow
    hcomplete hB hRm hKc hKd le_rfl
  obtain ⟨G, hG, hgrad⟩ := canonical_complete_distance_heat_gradient_on_window p g K
    (δ := δ / 2) (by positivity) (by linarith) hn hflow hcomplete hB hRm hKc hKd
  have hRm' : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B := by
    simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] using hRm
  obtain ⟨hRic, Λ, hΛ, hlower, hupper⟩ :=
    hamilton_reference_geometry g hab (by omega) hB hflow (hcomplete b ⟨hab.le, le_rfl⟩) hRm'
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
  let θ := (Module.finrank ℝ E : ℝ) ^ 2 * B
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by
    exact_mod_cast (show 1 ≤ Module.finrank ℝ E by omega))) hB
  have hθ : 0 ≤ θ := mul_nonneg (sq_nonneg _) hB
  apply heat_hessian_square_bound_on_interior_window (g b) (hcomplete b ⟨hab.le, le_rfl⟩)
    hn g hflow hδ hδb hΛ hκ hθ hB hθ hG.le hRic
    (compactDataEvolution g K a F) hreg heq hgrad hRm hlower hupper ?_ ?_
  · intro t ht x
    have hs := (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g t) x).trans
      (mul_le_mul_of_nonneg_left (hRm' t (Ioo_subset_Icc_self ht) x) (sq_nonneg _))
    exact (abs_le.mp hs).1
  · intro t ht x
    exact abs_volume_rate_le_of_curvature_bound g hflow hRm' ht x

end RicciFlow.Analysis.Heat.Evolving
