/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelNormedInitial
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelMixedInitial

/-!
# Original smooth initial-regularity contract

The same original kernel has uniform Cm initial traces, genuine one-sided
smoothness, its exact initial generator, and all differentiated mixed-jet
equations in the original finite-dimensional normed manifold model.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The full smooth initial-regularity conclusion for the same original
potential kernel: arbitrary finite chart norms, a modulus uniform in both
time endpoints, genuine initial derivatives and every mixed-jet equation. -/
theorem IsEvolvingPotentialKernel.initial_regularity
    [NeZero (Module.finrank ℝ E)]
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    {ι : Type*} [Fintype ι] (C : ι → CompactPreferredChartCore I M) (m : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (s : ℝ) (hs : s ∈ Ico a b) :
    (∃ hS : ∀ t ∈ Icc s b, ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K s φ t),
      Tendsto (finiteChartJetFamily C m (Icc s b) (kernelEvolution g K s φ) hS)
        (𝓝[Icc s b] s) (𝓝 (finiteChartJetObservation C m φ (hφ.of_le (by simp))))) ∧
    (∃ hS : ∀ p : {w : Icc a b × Icc a b // w.1.val ≤ w.2.val},
        ContMDiff I 𝓘(ℝ, ℝ) m (kernelEvolution g K p.val.1.val φ p.val.2.val),
      ∀ ε > 0, ∃ δ > 0, ∀ p : {w : Icc a b × Icc a b // w.1.val ≤ w.2.val},
        p.val.2.val - p.val.1.val < δ →
        ‖finiteChartJetObservation C m (kernelEvolution g K p.val.1.val φ p.val.2.val) (hS p) -
          finiteChartJetObservation C m φ (hφ.of_le (by simp))‖ < ε) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Icc s b ×ˢ univ) ∧
    (∀ x, HasDerivWithinAt (fun r => kernelEvolution g K s φ r x)
      (laplacianSubPotential (g s) (Q s) φ x) (Icc s b) s) ∧
    ∀ (center : M) (k n : ℕ),
      ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedDerivWithin n
        (fun r => iteratedFDeriv ℝ k
          (kernelEvolution g K s φ r ∘ (extChartAt I center).symm) p.2) (Icc s b) p.1)
        (Icc s b ×ˢ (extChartAt I center).target) ∧
      ∀ t ∈ Icc s b, ∀ v ∈ (extChartAt I center).target,
        HasDerivWithinAt (iteratedDerivWithin n
          (fun r => iteratedFDeriv ℝ k
            (kernelEvolution g K s φ r ∘ (extChartAt I center).symm) v) (Icc s b))
          (iteratedDerivWithin n (fun r => iteratedFDeriv ℝ k
            (laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r) ∘
              (extChartAt I center).symm) v) (Icc s b) t) (Icc s b) t := by
  have hab : a ≤ b := hs.1.trans hs.2.le
  exact ⟨hK.toIsClassicalPotentialKernelCore.smooth_initial_trace hab hg hQ C m φ hφ s hs,
    hK.toIsClassicalPotentialKernelCore.uniform_smooth_initial hab hg hQ C m φ hφ,
    hK.smoothInitial s hs φ hφ,
    hK.initial_generator hg (PotentialLocallySmoothOn.continuousOn hQ) s hs φ hφ,
    fun center k n => ⟨hK.mixed_initial_jets_contDiffOn s hs φ hφ center k n,
      fun t ht v hv => hK.mixed_spatial_time_equation hg hQ s hs φ hφ center k n t ht v hv⟩⟩

end RicciFlow.Analysis.Heat.Evolving
