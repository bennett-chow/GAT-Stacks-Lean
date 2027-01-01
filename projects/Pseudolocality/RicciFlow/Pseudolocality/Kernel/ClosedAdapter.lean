/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation

/-! # The original basic closed kernel and its Ricci adjoint specialization -/

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Topology Manifold
namespace RicciFlow.Pseudolocality.Kernel
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The basic general-metric producer retains the same kernel, actual adjoint
terminal-data evolution, restriction law and exact-domain uniqueness. -/
theorem exists_closed_kernel_basic_and_adjoint [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K ∧
      AdjointTerminalDataLaw g K a b ∧ RestrictionLaw g K a b ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel g a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨K, hK, huniq⟩ := exists_unique_evolving_heat_kernel a b hab g hg
  have hA := analyticOutputs_of_full_kernel hK hab hg
  exact ⟨K, hK, hA.adjointData, hK.restrictionLaw hg, huniq⟩

/-- Construct the original kernel and specialize its actual volume rate and
adjoint equation, without using a Ricci output bundle or a Harnack conclusion. -/
theorem exists_closed_kernel_with_ricci_adjoint [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b) :
    ∃ K : KernelFunction M, IsEvolvingHeatKernel S.base.metric a b K ∧
      AdjointTerminalDataLaw S.base.metric K a b ∧ RestrictionLaw S.base.metric K a b ∧
      (∀ t ∈ Icc a b, ∀ x, volumeRateWithin S.base.metric a b t x = -S.scalar t x) ∧
      (∀ T ∈ Ioc a b, ∀ p, ∀ s ∈ Ico a T, ∀ y,
        HasDerivWithinAt (fun r => K p T y r)
          (-sliceLaplacian S.base.metric s (fun z => K p T z s) y +
            S.scalar s y * K p T y s) (Icc a T) s) ∧
      ∀ K' : KernelFunction M, IsEvolvingHeatKernel S.base.metric a b K' →
        EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  obtain ⟨K, hK, hAdj, hRes, huniq⟩ :=
    exists_closed_kernel_basic_and_adjoint S.base.metric hab hg
  exact ⟨K, hK, hAdj, hRes,
    fun _ ht x => ricci_volumeRateWithin_eq_neg_scalar S hS hab hcarrier hreg hg ht x,
    fun _ hT p _ hs y => ricci_kernel_adjoint S hS hab hcarrier hreg hg hK hT hs p y,
    huniq⟩

end RicciFlow.Pseudolocality.Kernel
