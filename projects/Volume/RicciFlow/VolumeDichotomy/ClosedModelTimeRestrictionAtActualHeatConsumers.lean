/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalFullMassAtlasEntropy
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # The actual two-point kernel and local dimension on the soliton clock -/
noncomputable section
open Set Bamler Bamler.MetricFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u

private theorem negative_model_times {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (full : Q.times = Iic 0) : Q.times ∩ Iio (0 : ℝ) = Iio 0 := by
  rw [full,inter_eq_right.mpr Iio_subset_Iic_self]

/-- On the negative-time soliton model the ordinary kernel is the original
two-point density, including its zero values outside the regular set. -/
theorem tangent_negative_kernel_is_original {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (full : Q.times = Iic 0) (x y : (tangentNegativeFlow Q).SpaceTime) :
    (tangentNegativeFlow Q).regularPartHeatKernel x y =
      Q.flow.regularPartHeatKernel ⟨⟨x.time,x.time.2.1⟩,x.point⟩
        ⟨⟨y.time,y.time.2.1⟩,y.point⟩ := by
  have times := negative_model_times full
  have past (s : ℝ) (hs : s ∈ Q.times) : ∃ t ∈ Q.times, t < s :=
    ⟨s-1,full.ge ((sub_one_lt s).le.trans (full.le hs)),sub_one_lt s⟩
  have earlier (s : ℝ) (hs : s ∈ Q.times ∩ Iio (0 : ℝ)) : ∃ t ∈ Q.times ∩ Iio (0 : ℝ), t < s :=
    ⟨s-1,times.ge ((sub_one_lt s).trans hs.2),sub_one_lt s⟩
  have op : IsOpen (Q.times ∩ Iio (0 : ℝ)) := times.symm ▸ isOpen_Iio
  exact closedLimit_regularPartHeatKernel_restrict_time Q.flow inter_subset_left
    (full.symm ▸ ordConnected_Iic) past (times.symm ▸ ordConnected_Iio) earlier
    (op.preimage continuous_subtype_val) x y

/-- A native chart hit on the action's negative clock gives the local dimension
at the identical original point on the strict-past clock of Appendix B. -/
theorem tangent_negative_local_dimension_iff_strict_past
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (full : Q.times = Iic 0)
    (s : ↥(Q.times ∩ Iio (0 : ℝ))) (x : Q.flow.Slice ⟨s, s.2.1⟩) (n : ℕ) :
    (tangentNegativeFlow Q).HasLocalDimension ⟨s,x⟩ n ↔
      (closedLimitStrictPast Q full).HasLocalDimension ⟨⟨s,s.2.2⟩,x⟩ n := by
  have times := negative_model_times full
  have op : IsOpen (Q.times ∩ Iio (0 : ℝ)) := times.symm ▸ isOpen_Iio
  exact (hasLocalDimension_restrict_iff (F := Q.flow) inter_subset_left
    (times.symm ▸ ordConnected_Iio) (op.preimage continuous_subtype_val)
    (fun r => isLeftAccumulationTime_of_isOpen op r.2) ⟨s,x⟩ n).trans
      (hasLocalDimension_restrict_iff (F := Q.flow) (Iio_subset_Iic_self.trans full.ge)
        ordConnected_Iio (isOpen_Iio.preimage continuous_subtype_val)
        (fun r => isLeftAccumulationTime_of_isOpen isOpen_Iio r.2) ⟨⟨s,s.2.2⟩,x⟩ n).symm

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The pointwise ordinary heat kernel tested on the soliton action is the
same density as on the original open comparison rows, for both prescribed
points and all time orders. -/
theorem original_comparison_kernel_on_negative_model_clock (full : Q.times = Iic 0) :
    let R := P.originalOpenPairs none
    let physical (z : (tangentNegativeFlow Q).SpaceTime) : R.flow.SpaceTime :=
      ⟨⟨z.time,z.time.2.2,z.time.2.1⟩,z.point⟩
    ∀ x y, (tangentNegativeFlow Q).regularPartHeatKernel x y =
      R.flow.regularPartHeatKernel (physical x) (physical y) := by
  intro R physical x y
  exact (tangent_negative_kernel_is_original full x y).trans
    (P.original_open_kernel_eq full (physical x) (physical y)).symm

end ClosedNoncollapsedLimitPresentation

end RicciFlow.VolumeDichotomy
