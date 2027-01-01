/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLimitSliceStarMass
import RicciFlow.VolumeDichotomy.ClosedLineKernelContinuity

/-! # Regular terminal poles determine the full line splitting law

At each individual strict-past time the distinguished probability gives
full mass to the four-dimensional regular points. Its full support makes
those poles dense. This lets the all-pole transition identity in Appendix B
use product identities with regular later pole, at every strict time pair.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- In each prescribed slice the singular set has zero distinguished mass. -/
theorem ClosedNoncollapsedLimitPresentation.ae_four_regular_poles
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (t : Iio h) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let T : Q.times := ⟨t, ι t.2⟩
    ∀ᵐ y ∂(Q.conjugate.probability T : Measure (Q.flow.Slice T)),
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t, y⟩ 4 := by
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let F := Q.flow.restrict ι
  obtain ⟨C,hC,hball⟩ := P.strictPast_slice_star_mass hdim full hH t.2
  exact ae_regular_of_slice_star_mass (F := F) (IsHConcentrated.restrict Q.flow hH ι)
    hd t (Q.conjugate.probability ⟨t,ι t.2⟩ : Measure (Q.flow.Slice ⟨t,ι t.2⟩))
    (by norm_num : (0:ℝ≥0) < 1/2) hC hball

/-- In each prescribed slice the distinguished probability has a dense
set of four-dimensional regular poles. -/
theorem ClosedNoncollapsedLimitPresentation.dense_four_regular_poles
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (t : Iio h) :
    Dense {y : (closedLimitStrictPast Q full).Slice t |
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t, y⟩ 4} := by
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let μ := (Q.conjugate.probability ⟨t,ι t.2⟩ : Measure (Q.flow.Slice ⟨t,ι t.2⟩))
  let : μ.IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ μ).mpr (Q.fullSupport ⟨t,ι t.2⟩)
  exact μ.dense_of_ae (P.ae_four_regular_poles hdim full hH hd t)

/-- The full all-pole product conclusion requires the joint law at
regular later poles once the complete spatial identifications exist.
The earlier slice and both time arguments retain their original values. -/
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_pole_rows
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (F : MetricFlow.{u} (Iio h))
    (e : ∀ t, WithLp 2 (F.Slice t × ℝ) ≃ᵢ (closedLimitStrictPast Q full).Slice t)
    (hrows : ∀ s t (hst : s < t) (y : (closedLimitStrictPast Q full).Slice t),
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t, y⟩ 4 →
      closedLineProductRow (closedLimitStrictPast Q full) F e s t hst.le y =
        (closedLimitStrictPast Q full).kernelProbability s t hst.le y) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) :=
  interiorGaussianSplit_of_dense_rows _ F e _ (P.dense_four_regular_poles hdim full hH hd) hrows

end RicciFlow.VolumeDichotomy
