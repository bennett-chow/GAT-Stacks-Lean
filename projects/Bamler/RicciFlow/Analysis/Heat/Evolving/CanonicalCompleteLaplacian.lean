/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteDensity
import RicciFlow.Analysis.Entropy.CompleteLaplacianBound
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # Coarse Laplacian lower bound for the same canonical complete kernel -/
set_option autoImplicit false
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


/-- The canonical density inherits the actual complete-flow Laplacian bound,
with no assumed Laplacian estimate or derivative curvature bound. -/
theorem canonical_complete_laplacian_lower
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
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
    let u := terminalDensity K p b
    ∀ τ ∈ Ioc 0 (b - a), ∀ x,
      -(3 * (Module.finrank ℝ E : ℝ) ^ 2 * B / 2 +
        8 * (Module.finrank ℝ E : ℝ) / τ) * u τ x ≤
          laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x := by
  obtain ⟨hu, hp, heq, _⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  dsimp only
  intro τ hτ x
  apply RicciFlow.Analysis.Entropy.complete_conjugate_laplacian_lower g hn hB hflow hcomplete
    (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x) (terminalDensity K p b) hu hp
    (fun s hs x => by
      simpa only [metricCov, LeviCivita_eq_leviCivitaConnectionOfMetric] using heq s hs x) hτ x

/-- The original compact positive-time-window Laplacian contract, with the
constant chosen before time and space and including the oldest time face. -/
theorem canonical_complete_laplacian_lower_on_window
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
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
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ τ ∈ Icc δ (b - a), ∀ x,
        -C * terminalDensity K p b τ x ≤
          laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (terminalDensity K p b τ) x := by
  intro δ hδ
  let n : ℝ := Module.finrank ℝ E
  let C := 3 * n ^ 2 * B / 2 + 8 * n / δ
  have hnpos : 0 < n := by
    dsimp only [n]
    exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro τ hτ x
  have ht : τ ∈ Ioc 0 (b - a) := ⟨hδ.trans_le hτ.1, hτ.2⟩
  have hb := canonical_complete_laplacian_lower p g K hab hn hflow hcomplete hB hRm hKc hKd
    τ ht x
  have hp := (canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd).2.1
    τ ht x
  have htime : 8 * n / τ ≤ 8 * n / δ :=
    div_le_div_of_nonneg_left (by positivity) hδ hτ.1
  have hco : -(C) ≤ -(3 * n ^ 2 * B / 2 + 8 * n / τ) := by
    dsimp only [C]
    linarith only [htime]
  exact (mul_le_mul_of_nonneg_right hco hp.le).trans hb

end RicciFlow.Analysis.Heat.Evolving
