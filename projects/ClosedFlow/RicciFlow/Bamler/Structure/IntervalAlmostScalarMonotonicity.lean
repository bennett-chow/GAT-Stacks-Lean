/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostScalarMonotonicity
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Scalar almost monotonicity on the original interval -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original scalar expectation has the source one-sided comparison for every
positive target tolerance, with all analytic slab data derived. -/
theorem IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon_on_interval
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y t₁ t₂ : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) + ε := by
  have haT : splittingStart T δ r < T :=
    sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected hinterval haT h.time_domain
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T δ r) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension h.time_domain
  have hKslab := hK (splittingStart T δ r) T haT h.time_domain
  have hreg : Ioo (splittingStart T δ r) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans h.time_domain)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  exact h.integral_tau_scalar_le_add_epsilon hS hKslab hg le_rfl le_rfl hreg h.time_domain
    hε hsmall hanchor ht₁ ht₂ horder

end RicciFlow.Bamler.Structure
