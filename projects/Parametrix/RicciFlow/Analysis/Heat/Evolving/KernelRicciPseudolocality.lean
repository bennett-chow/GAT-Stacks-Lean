/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalLower

/-!
# The exact original closed Ricci-kernel producer for Pseudolocality

One actual constructed full kernel carries every original analytic and Ricci
output, including both closed equation faces, weighted identities and terminal
pairings, pointwise Harnack sign and the exact diagonal lower bound. Uniqueness
is on precisely the original kernel domain. No endpoint output is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Every original Ricci output follows for an already supplied full kernel,
without a connectedness or nonemptiness assumption and without assuming any
analytic output. The actual same kernel's analytic laws are constructed. -/
theorem ricciOutputs_of_full_kernel {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K) :
    ClosedRicciOutputs S K a b := by
  have hA := analyticOutputs_of_full_kernel hK hab hg
  exact {
    weightedIdentities := closed_weighted_identities S hS hreg hg hK
    volumeRate := fun _ ht y => ricci_volumeRateWithin_eq_neg_scalar S hS hab hcarrier hreg hg ht y
    equation := fun _ hT p _ hs y => ricci_kernel_adjoint S hS hab hcarrier hreg hg hK hT hs p y
    harnack := fun _ hT p _ hτ y => terminalV_nonpos S hS hreg hg hK hA.weightedEntropy hT hτ p y
    pairing := fun _ hT p _ hs _ hφ hφpos =>
      closed_harnack_pairing S hS hreg hg hK hA.weightedEntropy hT p hs hφ hφpos
    diagonalLower := fun _ hT p _ hτ C hC => terminalDensity_diagonal_lower S hS hreg hg hK
      hA.weightedEntropy hA.diagonal hT hτ p C hC }

variable [ConnectedSpace M]

/-- The unchanged original closed Ricci consumer endpoint, with the kernel,
all analytic and Ricci fields, and exact-domain uniqueness constructed from
only the original geometric hypotheses. -/
theorem exists_unique_closed_ricci_kernel_for_pseudolocality {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a b : ℝ) :
    closedRicciKernelForPseudolocalityStatement S a b := by
  intro hab hS hcarrier hreg hg
  obtain ⟨K, hK, hunique⟩ := exists_unique_evolving_heat_kernel a b hab S.base.metric hg
  exact ⟨K, hK, analyticOutputs_of_full_kernel hK hab hg,
    ricciOutputs_of_full_kernel S hS hab hcarrier hreg hg hK, hunique⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
