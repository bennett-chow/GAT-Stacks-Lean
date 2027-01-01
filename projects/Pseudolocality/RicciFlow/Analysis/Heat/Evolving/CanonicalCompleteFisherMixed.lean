/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteFisher
import RicciFlow.Analysis.Parabolic.Fisher.MixedEnergy
import RicciFlow.Analysis.Heat.Evolving.CanonicalCompleteEntropy
import RicciFlow.Analysis.Parabolic.Fisher.ConjugateEntropy
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingEntropy
import RicciFlow.Analysis.Heat.Evolving.CompleteMovingIntegrability
import RicciFlow.Analysis.Heat.Evolving.CompleteEntropyGeometry
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.RetainedGaussianEstimates
import RicciFlow.Analysis.Heat.Evolving.GeometricCoresFromRicciFlow
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian

/-! # Complete entropy for the kernel determined by actual heat evolution -/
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
  {a b B B₁ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The full original coarse-Fisher contract, including the mixed-term
integrability, exact factor-two square-root bound and zero limit for arbitrary
weights with finite uniform weighted L2 gradient energy. -/
theorem canonical_complete_fisher_and_mixed_terms
    (p : M) (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (g t) x 4
        (metricRm04At (g t) x)) ≤ B)
    (hDRm : ∀ t ∈ Icc a b, ∀ x : M,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1 (g t) x ≤ B₁)
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKd : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∀ s, a ≤ s → s ≤ b →
        IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D)
 :
    let u := terminalDensity K p b
    (∀ τ ∈ Ioc 0 (b - a), Integrable (fun x =>
      (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x)
      (riemannianVolumeMeasure I M (g (b - τ)))) ∧
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ ≤ b - a ∧
    (∀ τ ∈ Ioc 0 τ₀,
      (∫ x, (g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
        (gradientFun (g (b - τ)) (u τ) x) / u τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ C / τ) ∧
    ∀ (h : ℝ → M → ℝ) (G : ℝ), 0 ≤ G →
      (∀ τ ∈ Ioc 0 τ₀, (∫⁻ x, ENNReal.ofReal (u τ x *
        (g (b - τ)).inner x (gradientFun (g (b - τ)) (h τ) x)
          (gradientFun (g (b - τ)) (h τ) x))
        ∂riemannianVolumeMeasure I M (g (b - τ))) ≤ ENNReal.ofReal (G ^ 2)) →
      let J := fun τ => ∫ x, u τ x * (g (b - τ)).inner x
        (gradientFun (g (b - τ)) (terminalPotential (Module.finrank ℝ E) K p b τ) x)
        (gradientFun (g (b - τ)) (h τ) x) ∂riemannianVolumeMeasure I M (g (b - τ))
      (∀ τ ∈ Ioc 0 τ₀, Integrable (fun x => u τ x * (g (b - τ)).inner x
        (gradientFun (g (b - τ)) (terminalPotential (Module.finrank ℝ E) K p b τ) x)
        (gradientFun (g (b - τ)) (h τ) x)) (riemannianVolumeMeasure I M (g (b - τ))) ∧
        |2 * τ * J τ| ≤ 2 * G * Real.sqrt C * Real.sqrt τ) ∧
      Tendsto (fun τ => 2 * τ * J τ) (𝓝[Ioc 0 τ₀] 0) (𝓝 0) := by
  obtain ⟨hI, C, τ₀, hC, hτ₀, hτL, hIb⟩ := canonical_complete_fisher_information
    p g K hab hn hflow hcomplete hB hRm hDRm hKc hKd
  obtain ⟨hu, hp, heq, hm, P, hP, hamp⟩ :=
    canonical_complete_density_inputs p g K hab hn hflow hcomplete hB hRm hKc hKd
  refine ⟨hI, C, τ₀, hC, hτ₀, hτL, hIb, ?_⟩
  intro h G hG henergy
  have hsmall {τ : ℝ} (hτ : τ ∈ Ioc 0 τ₀) : τ ∈ Ioc 0 (b - a) :=
    ⟨hτ.1, hτ.2.trans hτL⟩
  have hh (τ : ℝ) (hτ : τ ∈ Ioc 0 τ₀) :=
    mixed_entropy_gradient_of_energy_bound (g (b - τ))
      (riemannianVolumeMeasure I M (g (b - τ))) (Module.finrank ℝ E)
      (u := terminalDensity K p b τ)
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hsmall hτ, mem_univ x⟩)) (hp τ (hsmall hτ)) hτ.1 hC.le hG (h τ)
      (hI τ (hsmall hτ)) (hIb τ hτ) (henergy τ hτ)
  refine ⟨hh, ?_⟩
  exact tendsto_zero_of_sqrt_time_bound (fun τ hτ => (hh τ hτ).2)

end RicciFlow.Analysis.Heat.Evolving
