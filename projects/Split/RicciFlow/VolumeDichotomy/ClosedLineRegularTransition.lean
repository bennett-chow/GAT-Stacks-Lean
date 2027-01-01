/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineRegularPoleRows
import RicciFlow.VolumeDichotomy.RegularSliceTransitionMass

/-! # Detecting the full transition law on the regular locus of both slices -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- At every pair of distinct strict-past times the original later
regular poles suffice. On the earlier regular set even domination by the
candidate product probability suffices: its total mass is already one. -/
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_transition_domination
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (F : MetricFlow.{u} (Iio h))
    (e : ∀ t, WithLp 2 (F.Slice t × ℝ) ≃ᵢ (closedLimitStrictPast Q full).Slice t)
    (hlocal : ∀ s t (hst : s < t) (y : (closedLimitStrictPast Q full).Slice t),
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t, y⟩ 4 →
      ((closedLimitStrictPast Q full).kernel s t hst.le y).restrict
        {x | (closedLimitStrictPast Q full).HasLocalDimension ⟨s,x⟩ 4} ≤
        (closedLineProductRow (closedLimitStrictPast Q full) F e s t hst.le y : Measure _)) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let μ := Q.conjugate.restrict Q.flow ι
  apply P.interiorGaussianSplit_of_regular_pole_rows hdim full hH hd F e
  intro s t hst y hy
  have hac := closedLine_kernel_absolutelyContinuous_distinguished (closedLimitStrictPast Q full)
    μ s t hst y
  have hreg := hac.ae_le (P.ae_four_regular_poles hdim full hH hd s)
  have hle := hlocal s t hst y hy
  let S := {x | (closedLimitStrictPast Q full).HasLocalDimension ⟨s, x⟩ 4}
  have hfull : ∀ᵐ x ∂(closedLimitStrictPast Q full).kernel s t hst.le y, x ∈ S := hreg
  rw [Measure.restrict_eq_self_of_ae_mem (s := S) hfull] at hle
  exact ProbabilityMeasure.toMeasure_injective (Measure.eq_of_le_of_isProbabilityMeasure hle).symm

end RicciFlow.VolumeDichotomy
