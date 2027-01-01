/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineRegularPoleRows
import RicciFlow.VolumeDichotomy.ClosedRegularPartHeat
import RicciFlow.Bamler.MetricFlow.Support
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Compact regular cores of every original transition row

Bamler III v2, Theorem 15.28(d). The terminal pole may be singular. The
absolute continuity at positive time separation applies on its own past.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u

/-- Every original transition row is absolutely continuous with respect to
the prescribed conjugate flow on every strictly earlier slice. -/
theorem original_kernel_absolutelyContinuous_conjugate {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) (p : F.Slice t) :
    F.kernel s t hst.le p ≪ (μ.probability s : Measure (F.Slice s)) := by
  let J := I ∩ Iic (t : ℝ)
  let hj : J ⊆ I := inter_subset_left
  exact ConjugateHeatFlow.absolutelyContinuous (F.restrict hj) (F.conjugateHeatKernel t p)
    (μ.restrict F hj) ⟨s, s.2, hst.le⟩ ⟨t, t.2, mem_Iic.mpr (le_refl (t : ℝ))⟩ hst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- A regular compact set captures any prescribed mass below one of the
actual transition from any later pole, on the same original slice. -/
theorem ClosedNoncollapsedLimitPresentation.exists_regular_compact_kernel_core
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (s t : Iio h) (hst : s < t) (p : (closedLimitStrictPast Q full).Slice t)
    (a : ℝ≥0∞) (ha : a < 1) :
    let F := closedLimitStrictPast Q full
    ∃ K : Set (F.Slice s), K ⊆ {x | F.HasLocalDimension ⟨s, x⟩ 4} ∧ IsCompact K ∧
      a < F.kernel s t hst.le p K := by
  intro F
  let hj : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let μ := F.kernel s t hst.le p
  let : IsProbabilityMeasure μ := (F.kernelProbability s t hst.le p).property
  let U := {x : F.Slice s | F.HasLocalDimension ⟨s, x⟩ 4}
  have hab := original_kernel_absolutelyContinuous_conjugate F
    (Q.conjugate.restrict Q.flow hj) s t hst p
  have hae : ∀ᵐ x ∂μ, x ∈ U :=
    (P.ae_four_regular_poles hdim full hH hd s).filter_mono hab.ae_le
  have hmass : μ U = 1 := by
    rw [measure_congr (ae_eq_univ.mpr (ae_iff.mp hae)), measure_univ]
  apply (isOpen_four_regular_slice F s).measurableSet.exists_lt_isCompact_of_ne_top
  · exact measure_ne_top _ _
  · change a < μ U
    rwa [hmass]

end RicciFlow.VolumeDichotomy
