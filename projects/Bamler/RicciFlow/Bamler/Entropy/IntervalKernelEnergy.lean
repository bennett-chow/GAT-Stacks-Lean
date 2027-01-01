/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy
import RicciFlow.Bamler.Entropy.PointedRicciEnergyBound
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # Original-interval kernel gradient, scalar and Ricci energies

The original interval Ricci law supplies the solution and smoothness contracts.
The full original kernel restricts to the admitted slab; no replacement flow,
connectedness premise or target energy bound is supplied.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel-potential gradient energy on the original interval, including
dimension zero. -/
theorem kernelPotential_gradient_energy_le_on_interval
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s T Rmin : ℝ} (hsT : s < T) (hslab : Icc s T ⊆ J.carrier) (p : M)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, normGradSqFun (S.base.metric s) (kernelPotential S.base.metric K s T p) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (T - s)) - Rmin := by
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hsT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric s T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo s T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hKslab := hK s T hsT hslab
  exact kernelPotential_gradient_energy_le S hS hKslab hg le_rfl hsT le_rfl
    hreg hslab p hR

/-- The actual scalar mean with its sharp dimension and backward-time coefficient. -/
theorem integral_conjugate_scalar_le_dim_div_backward_time_on_interval
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s T : ℝ} (hsT : s < T) (hslab : Icc s T ⊆ J.carrier)
    (hn : 0 < Module.finrank ℝ E) (p : M) :
    (∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (T - s)) := by
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hsT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric s T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo s T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hKslab := hK s T hsT hslab
  exact integral_conjugate_scalar_le_dim_div_backward_time S hS hKslab hg
    hreg hslab le_rfl hsT le_rfl hn p

/-- The original Ricci energy is time integrable, including singleton windows, with an
explicit budget. -/
theorem conjugate_ricci_energy_integrable_and_le_on_interval
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s d T Rmin : ℝ} (hsd : s ≤ d) (hdT : d < T) (hslab : Icc s T ⊆ J.carrier)
    (hn : 0 < Module.finrank ℝ E) (p : M)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) - Rmin) / 2 := by
  have hsT : s < T := hsd.trans_lt hdT
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hsT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric s T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo s T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hKslab := hK s T hsT hslab
  exact conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower S hS hKslab hg
    hreg hslab le_rfl hsd hdT le_rfl hn p hR

end RicciFlow.Bamler.Entropy
