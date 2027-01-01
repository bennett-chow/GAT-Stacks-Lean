/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompleteWeightedEntropy
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Actual canonical complete kernel with weighted entropy at all terminal poles -/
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

/-- The original complete bounded-curvature geometry constructs one positive
mass-one canonical kernel with composition and the full weighted terminal entropy
law at every terminal pole. No kernel or analytic estimate is an input. -/
theorem exists_canonical_complete_kernel_with_weighted_entropy
    (p : M) (g : ℝ → SmoothRiemannianMetric I M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
 :
    ∃ K : KernelFunction M,
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
        (kernelUncurry K) (kernelDomain M a b) ∧
      KernelSmoothOn (I := I) K a b ∧
      (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
        ∀ s, a ≤ s → s ≤ b →
          IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
          ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 < K x t y s) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) = 1) ∧
      (∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
        Integrable (fun z => K x t z r * K z r y s) (riemannianVolumeMeasure I M (g r)) ∧
        K x t y s = ∫ z, K x t z r * K z r y s ∂riemannianVolumeMeasure I M (g r)) ∧
      (∀ T ∈ Ioc a b, ∀ p : M, ∀ (w : ℝ → M → ℝ) (w₀ : ℝ),
        (∀ τ ∈ Ioc (0 : ℝ) (T - a), Measurable (w τ)) →
        (∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) (T - a), ∀ y, |w τ y| ≤ B) →
        Tendsto (Function.uncurry w)
          (𝓝[Ioc (0 : ℝ) (T - a) ×ˢ (univ : Set M)] (0, p)) (𝓝 w₀) →
        (∀ τ ∈ Ioc (0 : ℝ) (T - a),
          Integrable (fun y => terminalPotential (Module.finrank ℝ E) K p T τ y *
            terminalDensity K p T τ y * w τ y)
            (riemannianVolumeMeasure I M (g (T - τ)))) ∧
        Tendsto (fun τ => ∫ y, terminalPotential (Module.finrank ℝ E) K p T τ y *
          terminalDensity K p T τ y * w τ y ∂riemannianVolumeMeasure I M (g (T - τ)))
          (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * w₀))) := by
  obtain ⟨L, A, hmono, hcores, hcover, hgeometry, ι, hι, boxes, φ, K,
    hφ, hcoverB, hnhds, hjets, hpos, hpoint, hmass, hmassLater, hsm, hKs, heq, hlu,
    hweakEarlier, hweakLater, hdata, hfinite, hpole, hamp, hbarrier, hadjointBarrier,
    hconserved, hcomposition, hpositive, hcanonical, hrestriction, hleading, hdiag,
    hgauss⟩ := exists_canonical_complete_kernel_with_rough_gaussian p g hab hn
      hflow hcomplete hB hRm
  refine ⟨K, hsm, hKs, hdata, hpositive, ?_, hcomposition, ?_⟩
  · intro s t has hst htb x
    exact ⟨(hmass s t has hst htb x).1, hconserved s t has hst htb x⟩
  · intro T hT q w w₀ hw hb hl
    exact canonical_complete_weighted_entropy_limit q g K hn hflow hcomplete hB hRm
      hsm.continuousOn hdata hT w w₀ hw hb hl

end RicciFlow.Analysis.Heat.Evolving
