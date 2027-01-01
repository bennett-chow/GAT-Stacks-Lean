/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationFullJets
import RicciFlow.Analysis.Parabolic.LocalCylinder.FullJetEquationLimit

/-! # Both actual full-jet equations for the same observation-box limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

/-- Both equations pass to the actual full within-jets of the same scalar
limit on every closed observation box. The reflected equation retains the
original volume-rate coefficient and both original time faces. -/
theorem fullJet_equations_of_uniform_limit (B : KernelObservationBox I M a b)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsm : ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (kernelUncurry (A i).pullbackKernel ∘ B.pointMap) B.derivativeDomain)
    (v : ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ)
    (hzero : TendstoUniformlyOn
      (fun i => kernelUncurry (A (φ i)).pullbackKernel ∘ B.pointMap) v atTop B.observationSet)
    (hjets : ∀ k, TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k
        (kernelUncurry (A (φ i)).pullbackKernel ∘ B.pointMap) B.derivativeDomain)
      (iteratedFDerivWithin ℝ k v B.observationSet) atTop B.observationSet) :
    ∀ w ∈ B.observationSet,
      fullJetOperator B.observationSet v w ((1, 0), 0)
        (fun i => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i), 0))
        (B.laterPrincipal g w.1.1 w.1.2) ((0, B.laterDrift g w.1.1 w.1.2), 0) = 0 ∧
      fullJetOperator B.observationSet v w (0, (1, 0))
        (fun i => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
        (B.earlierPrincipal g w.2.1 w.2.2) (0, (0, B.earlierDrift g w.2.1 w.2.2)) =
          B.earlierPotential g w.2.1 w.2.2 * v w := by
  have heq := hφ.tendsto_atTop.eventually (B.eventual_fullJet_equations L A hcover hsm)
  intro w hw
  constructor
  · have hh := fullJet_equation_of_tendsto B.derivativeDomain B.observationSet
      (fun i => kernelUncurry (A (φ i)).pullbackKernel ∘ B.pointMap) v w ((1, 0), 0)
      (fun i => ((0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i), 0))
      (B.laterPrincipal g w.1.1 w.1.2) ((0, B.laterDrift g w.1.1 w.1.2), 0) 0
      (hzero.tendsto_at hw) ((hjets 1).tendsto_at hw) ((hjets 2).tendsto_at hw)
      (heq.mono fun i hi => by simpa only [zero_mul] using
        (hi w (B.observationSet_subset_derivativeDomain hw)).1)
    simpa only [zero_mul] using hh
  · exact fullJet_equation_of_tendsto B.derivativeDomain B.observationSet
      (fun i => kernelUncurry (A (φ i)).pullbackKernel ∘ B.pointMap) v w (0, (1, 0))
      (fun i => (0, (0, EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)))
      (B.earlierPrincipal g w.2.1 w.2.2) (0, (0, B.earlierDrift g w.2.1 w.2.2))
      (B.earlierPotential g w.2.1 w.2.2)
      (hzero.tendsto_at hw) ((hjets 1).tendsto_at hw) ((hjets 2).tendsto_at hw)
      (heq.mono fun i hi => (hi w (B.observationSet_subset_derivativeDomain hw)).2)

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
