/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Returning interior-pole regularity to the original, unshifted spacetime -/
open Set Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The interior-pole parameterization covers every actual strict-past
spacetime point. Open restriction of the time set preserves its regularity. -/
theorem closedLimitStrictPast_regular_of_all_interior_poles
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h)
    (hall : ∀ {b : ℝ} (hb : b < h) (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩),
      Q.flow.IsRegularPoint (closedLimitInteriorPole Q hfull hb z)) :
    ∀ (t : Iio h) (y : (closedLimitStrictPast Q hfull).Slice t),
      (closedLimitStrictPast Q hfull).IsRegularPoint ⟨t,y⟩ := by
  let ι : Iio h ⊆ Q.times := by rw [hfull]; exact Iio_subset_Iic_self
  have hleft (t : Iio h) : IsLeftAccumulationTime (Iio h) t :=
    Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Iio t
      ⟨⟨(t : ℝ)-1,by change (t : ℝ)-1 < h; linarith [show (t : ℝ) < h from t.2]⟩,
        by change (t : ℝ)-1 < t; linarith⟩
  rintro ⟨t,ht⟩ y
  apply (Bamler.MetricFlow.isRegularPoint_restrict_iff ι ordConnected_Iio
    (isOpen_Iio.preimage continuous_subtype_val) hleft _).mpr
  let a : Q.times := ⟨t+0,ι (by simpa using ht)⟩
  let b : Q.times := ⟨t,ι ht⟩
  have heq : a = b := Subtype.ext (add_zero t)
  have ha : ∀ z : Q.flow.Slice a, Q.flow.IsRegularPoint ⟨a,z⟩ := hall ht
  have hb : ∀ z : Q.flow.Slice b, Q.flow.IsRegularPoint ⟨b,z⟩ := heq ▸ ha
  exact hb y

end RicciFlow.VolumeDichotomy
