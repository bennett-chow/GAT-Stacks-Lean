/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelMass
import RicciFlow.Analysis.Heat.Evolving.KernelObservationEquationLimits
import RicciFlow.Analysis.Heat.Evolving.KernelObservationLocalEquations
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelLimit
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothClosedSets
import RicciFlow.Analysis.Calculus.Compactness.LocalLimitGluing

/-! # One retained kernel limit on a countable family of closed observation boxes -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Calculus.Compactness
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff NNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u v
variable {E F H H' : Type*} {M : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same retained subsequence and kernel simultaneously have both mass
bounds and the actual forward and reflected equations in all closed-box jets.
No second diagonal selection or change to either outer time face occurs. -/
theorem exists_covered_kernel_limit_with_mass_and_equations
    (hn : 0 < Module.finrank ℝ E) (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) :
    ∃ (ι : Type v) (_ : Countable ι) (B : ι → KernelObservationBox I M a b)
      (φ : ℕ → ℕ) (K : KernelFunction M), StrictMono φ ∧
      (kernelDomain M a b = ⋃ i, (B i).pointMap '' (B i).observationSet) ∧
      (∀ w ∈ kernelDomain M a b, ∃ i,
        (B i).pointMap '' (B i).observationSet ∈ 𝓝[kernelDomain M a b] w) ∧
      (∀ i, ContDiffOn ℝ ∞ (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet ∧
        TendstoUniformlyOn
          (fun n => kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap)
          (kernelUncurry K ∘ (B i).pointMap) atTop (B i).observationSet ∧
        ∀ k, TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ k
            (kernelUncurry (A (φ n)).pullbackKernel ∘ (B i).pointMap) (B i).derivativeDomain)
          (iteratedFDerivWithin ℝ k (kernelUncurry K ∘ (B i).pointMap) (B i).observationSet)
          atTop (B i).observationSet) ∧
      (∀ w ∈ kernelDomain M a b, 0 ≤ kernelUncurry K w) ∧
      (∀ w ∈ kernelDomain M a b,
        Tendsto (fun n => kernelUncurry (A (φ n)).pullbackKernel w) atTop
          (𝓝 (kernelUncurry K w))) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
        Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
        (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
        Integrable (fun x => K x t y s) (riemannianVolumeMeasure I M (g t)) ∧
        (∫ x, K x t y s ∂riemannianVolumeMeasure I M (g t)) ≤ Real.exp (C * (t - s))) ∧
      (∀ i, ∀ w ∈ (B i).observationSet,
        fullJetOperator (B i).observationSet (kernelUncurry K ∘ (B i).pointMap) w ((1, 0), 0)
          (fun j => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j), 0))
          ((B i).laterPrincipal g w.1.1 w.1.2) ((0, (B i).laterDrift g w.1.1 w.1.2), 0) = 0 ∧
        fullJetOperator (B i).observationSet (kernelUncurry K ∘ (B i).pointMap) w (0, (1, 0))
          (fun j => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)))
          ((B i).earlierPrincipal g w.2.1 w.2.2) (0, (0, (B i).earlierDrift g w.2.1 w.2.2)) =
            (B i).earlierPotential g w.2.1 w.2.2 * (kernelUncurry K ∘ (B i).pointMap) w) := by
  obtain ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass'⟩ :=
    exists_covered_kernel_limit_with_mass hn hg L A hcover
  refine ⟨ι, hι, B, φ, K, hφ, hB, hBn, hK, hpos, hlim, hmass, hmass', ?_⟩
  intro i
  exact (B i).fullJet_equations_of_uniform_limit L A hcover φ hφ
    ((B i).eventual_smoothness_and_bounds hn hg L A hcover).1
    (kernelUncurry K ∘ (B i).pointMap) (hK i).2.1 (hK i).2.2

end RicciFlow.Analysis.Heat.Evolving
