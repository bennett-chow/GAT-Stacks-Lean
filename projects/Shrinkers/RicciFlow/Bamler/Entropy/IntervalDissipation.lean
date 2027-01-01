/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedDissipationZero
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # Original-interval dissipation from the true zero-scale limit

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

/-- The actual zero-scale dissipation integral and W identity, controlled by the doubled-
scale Nash anchor. -/
theorem pointedDissipation_integrable_and_bound_on_interval
    [NeZero (Module.finrank ℝ E)]
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T L Y : ℝ} (hL : 0 < L) (hslab : Icc (T - 2 * L) T ⊆ J.carrier) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * L) T p) :
    IntervalIntegrable (pointedDissipation S.base.metric K T p) volume 0 L ∧
      (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) =
        -densityWEntropy (S.base.metric (T - L)) L (fun y => K p T y (T - L)) ∧
      0 ≤ (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) ∧
      (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) ≤ 2 * Y := by
  have haT : T - 2 * L < T := by linarith
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval haT hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric (T - 2 * L) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo (T - 2 * L) T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hKslab := hK (T - 2 * L) T haT hslab
  have hzero := pointedDissipation_integrable_and_integral_from_zero S hS hKslab hg
    le_rfl hreg hslab hL (show L ≤ T - (T - 2 * L) by linarith) p
  have hbound := integral_pointedDissipation_from_zero_le_of_nash_lower_bound S hS hKslab hg
    le_rfl hreg hslab hL (show 2 * L ≤ T - (T - 2 * L) by linarith) p hN
  exact ⟨hzero.1, hzero.2, hbound⟩

end RicciFlow.Bamler.Entropy
