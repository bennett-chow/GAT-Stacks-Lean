/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteSmoothDistanceExhaustionHessian
import RicciFlow.Geometry.Flow.RicciFlow.SmoothExhaustionTransport

/-! # One smooth proper exhaustion with uniform slab derivative bounds -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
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

/-- Complete bounded-curvature Ricci-flow geometry constructs one smooth
proper exhaustion with uniform actual gradient, Hessian and Laplacian bounds on
an interior closed slab. The same function has additive terminal-distance control. -/
theorem exists_complete_smooth_distance_exhaustion_with_slab_bounds
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    {σ c : ℝ} (haσ : a < σ) (hσc : σ < c) (hcb : c < b)
    (hn : 2 ≤ Module.finrank ℝ E) (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B) :
    ∃ C G H₀ : ℝ, 1 ≤ C ∧ 0 ≤ G ∧ 0 ≤ H₀ ∧ ∃ ρ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧
      (∀ x, 1 + (riemannianEDistOf (g b) p x).toReal ≤ ρ x ∧
        ρ x ≤ C + (riemannianEDistOf (g b) p x).toReal) ∧
      ∀ t ∈ Icc σ c, ∀ x,
        (g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x) ≤ G ∧
        (∀ v : TangentSpace I x, |hessFun (g t) ρ x v v| ≤ H₀ * (g t).inner x v v) ∧
        |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ (Module.finrank ℝ E : ℝ) * H₀ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hab := haσ.trans (hσc.trans hcb)
  obtain ⟨C, G, H₀, hC, hG, hH, ρ, hρ, hproper, hgrad, hhess, hcmp⟩ :=
    exists_complete_smooth_distance_exhaustion_with_hessian_at_interior p g
      haσ (hσc.trans hcb) hn hflow hcomplete hB hRm
  obtain ⟨G₁, H₁, hG₁, hH₁, hbound⟩ := hflow.uniform_smooth_function_bounds_on_slab
    haσ hσc hcb (hcomplete a ⟨le_rfl, hab.le⟩) (sq_nonneg B)
    (fun t ht x => (Real.sqrt_le_iff.mp (hRm t ht x)).2) hρ
    (show 0 ≤ max G H₀ from hG.le.trans (le_max_left _ _))
    (fun x => (hgrad x).trans (le_max_left _ _))
    (fun x v => (hhess x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (metric_inner_self_nonneg (g σ) x v)))
  exact ⟨C, G₁, H₁, hC, hG₁, hH₁, ρ, hρ, hproper, hcmp, hbound⟩

end RicciFlow.Analysis.Heat.Evolving
