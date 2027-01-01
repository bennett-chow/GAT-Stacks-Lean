import Continuation.DiracFirstJet.Donor.ChartCoefficients
import Continuation.DiracSecondCoordinate.Donor.CompactChartImage

/-! Actual compact cutoff image lies inside the genuine common coefficient domain. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartCoefficientExtension4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "CoeffIndex" => Option (Fin (Module.finrank ℝ E4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  [CompactSpace M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem compact_cutoff_image (a b : M) (χ : M → ℝ)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b)) :
    IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' tsupport χ) ∧
      ((fun x => toEuclidean (extChartAt I a x)) '' tsupport χ) ⊆
        chartCoefficientDomain (C := C) a b := by
  constructor
  · simpa only [Set.image_image] using
      ((image_extChartAt_compact_subset_target_of_subset (I := I)
        (isClosed_tsupport χ).isCompact hχa).1).image toEuclidean.continuous
  · rintro y ⟨x,hx,rfl⟩
    apply (mem_chartCoefficientDomain (C := C) a b _).mpr
    have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hχa hx
    simp only [ContinuousLinearEquiv.symm_apply_apply, chartInverse, (extChartAt I a).left_inv hxs]
    exact ⟨(extChartAt I a).map_source hxs,hχb hx⟩

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
