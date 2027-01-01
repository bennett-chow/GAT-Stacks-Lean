/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSolitonIdentities
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # The five weighted identities on the original interval -/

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

/-- All five literal weighted conclusions use the original metric, full kernel,
radius and entropy anchor. Analytic slab inputs and connectedness are derived. -/
theorem IsAlmostSelfsimilar.almost_soliton_identities_on_interval
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r α Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε := by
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
  exact h.almost_soliton_identities hS hKslab hg le_rfl le_rfl hreg h.time_domain
    hε hsmall hα hanchor

end RicciFlow.Bamler.Structure
