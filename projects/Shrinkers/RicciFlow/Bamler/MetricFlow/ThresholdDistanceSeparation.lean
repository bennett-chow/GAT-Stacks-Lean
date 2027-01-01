/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ThresholdDistance
import RicciFlow.Bamler.MetricFlow.Separation
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Bamler.MetricFlow.NaturalConvergence

/-! # What zero threshold distance determines

The threshold formula determines time and every strict-past kernel. This is
not an unconditional assertion that it separates the actual points: general
metric flows can have indistinguishable terminal histories.
-/

set_option autoImplicit false
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- The threshold distance controls transport at any fixed common-past time,
up to the time reserve. The reserve is explicit and the floor is unchanged. -/
theorem min_time_reserve_wasserstein_le_thresholdEDist
    (F : MetricFlow.{u} I) (floor : WithBot ℝ) (x y : F.SpaceTime)
    (r : I) (hrx : r ≤ x.time) (hry : r ≤ y.time) :
    min (ENNReal.ofReal (Real.sqrt (max (x.time : ℝ) y.time - r)))
      (wassersteinOnePrimal (F.kernelProbability r x.time hrx x.point)
        (F.kernelProbability r y.time hry y.point)) ≤ F.thresholdEDist floor x y := by
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hsx => le_iInf fun hsy => ?_
  rcases le_total s r with hsr | hrs
  · apply (min_le_left _ _).trans
    apply le_trans _ (le_max_left _ _)
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (sub_le_sub_left (show (s : ℝ) ≤ r from hsr) _))
  · exact (min_le_right _ _).trans ((F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      r s x.time y.time hrs hsx hsy x.point y.point).trans (le_max_right _ _))

/-- Below the available time reserve, the threshold distance bounds the
actual earlier kernel transport without any loss in the constant. -/
theorem wasserstein_le_thresholdEDist_of_lt_time_reserve
    (F : MetricFlow.{u} I) (floor : WithBot ℝ) (x y : F.SpaceTime)
    (r : I) (hrx : r ≤ x.time) (hry : r ≤ y.time)
    (hsmall : F.thresholdEDist floor x y <
      ENNReal.ofReal (Real.sqrt (max (x.time : ℝ) y.time - r))) :
    wassersteinOnePrimal (F.kernelProbability r x.time hrx x.point)
      (F.kernelProbability r y.time hry y.point) ≤ F.thresholdEDist floor x y := by
  rcases min_le_iff.mp (F.min_time_reserve_wasserstein_le_thresholdEDist
    floor x y r hrx hry) with h | h
  · exact False.elim (not_le_of_gt hsmall h)
  · exact h

/-- Zero threshold distance forces equality of the actual time coordinates. -/
theorem time_eq_of_thresholdEDist_eq_zero (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime) (hzero : F.thresholdEDist floor x y = 0) :
    x.time = y.time := by
  have h := F.sqrt_time_difference_le_thresholdEDist floor x y
  rw [hzero] at h
  have hs : Real.sqrt |(x.time : ℝ) - y.time| = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm h zero_le)) (Real.sqrt_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
    ((Real.sqrt_eq_zero (abs_nonneg _)).mp hs)))

/-- Zero threshold distance implies equality of all strict-past histories,
including comparison times earlier than the threshold floor. -/
theorem samePastHistory_of_thresholdEDist_eq_zero (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime) (hzero : F.thresholdEDist floor x y = 0) :
    F.SamePastHistory x y := by
  refine ⟨F.time_eq_of_thresholdEDist_eq_zero floor x y hzero, ?_⟩
  intro r hrx hry
  apply (wassersteinOnePrimal_eq_zero_iff _ _).mp
  apply le_antisymm _ zero_le
  rw [← hzero]
  apply F.wasserstein_le_thresholdEDist_of_lt_time_reserve floor x y r hrx.le hry.le
  rw [hzero, ENNReal.ofReal_pos, Real.sqrt_pos]
  exact sub_pos.mpr ((show (r : ℝ) < x.time from hrx).trans_le (le_max_left _ _))

private theorem eq_of_thresholdEDist_eq_zero_of_not_leftAccumulation
    (F : MetricFlow.{u} I) (floor : WithBot ℝ) (x y : F.SpaceTime)
    (hacc : ¬ IsLeftAccumulationTime I x.time) (hzero : F.thresholdEDist floor x y = 0) :
    x = y := by
  have ht := F.time_eq_of_thresholdEDist_eq_zero floor x y hzero
  rcases x with ⟨t, p⟩
  rcases y with ⟨u, q⟩
  change t = u at ht
  subst u
  unfold IsLeftAccumulationTime at hacc
  push Not at hacc
  obtain ⟨ε, hε, hgap⟩ := hacc
  have hmin : min (ENNReal.ofReal (Real.sqrt ε)) (edist p q) ≤
      F.thresholdEDist floor ⟨t, p⟩ ⟨t, q⟩ := by
    refine le_iInf fun s => le_iInf fun _ => le_iInf fun hst => le_iInf fun _ => ?_
    by_cases he : s = t
    · subst s
      have hc : F.thresholdCost ⟨t, p⟩ ⟨t, q⟩ t le_rfl le_rfl = edist p q := by
        simp [thresholdCost, F.kernelProbability_self, wassersteinOnePrimal_eq_wassersteinOne,
          wassersteinOne_dirac_dirac]
      rw [hc]
      exact min_le_right _ _
    · have hle : (s : ℝ) ≤ (t : ℝ) - ε := by
        by_contra h
        have hgt := hgap s s.property (lt_of_not_ge h)
        exact (not_le_of_gt (lt_of_le_of_ne hst he)) hgt
      apply (min_le_left _ _).trans
      apply le_trans _ (le_max_left _ _)
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      change ε ≤ max (t : ℝ) (t : ℝ) - (s : ℝ)
      rw [max_self]
      linarith
  rw [hzero] at hmin
  rcases min_le_iff.mp hmin with h | h
  · have hp : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt ε) := by
      rw [ENNReal.ofReal_pos, Real.sqrt_pos]
      exact hε
    exact False.elim (not_le_of_gt hp h)
  · have hpq : p = q := edist_eq_zero.mp (le_antisymm h zero_le)
    cases hpq
    rfl

/-- Zero threshold distance implies indistinguishability in the natural
metric-flow topology. The proof also covers times isolated from the left. -/
theorem inseparable_of_thresholdEDist_eq_zero (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime) (hzero : F.thresholdEDist floor x y = 0) :
    Inseparable x y := by
  by_cases hacc : IsLeftAccumulationTime I x.time
  · exact F.inseparable_of_samePastHistory x y hacc
      (F.samePastHistory_of_thresholdEDist_eq_zero floor x y hzero)
  · exact Inseparable.of_eq
      (eq_of_thresholdEDist_eq_zero_of_not_leftAccumulation F floor x y hacc hzero)

/-- A regular point cannot have zero threshold distance from any distinct
point, regular or singular. No concentration or time-continuity is assumed. -/
theorem IsRegularPoint.eq_of_thresholdEDist_eq_zero {F : MetricFlow.{u} I}
    {x y : F.SpaceTime} (hx : F.IsRegularPoint x) (floor : WithBot ℝ)
    (hzero : F.thresholdEDist floor x y = 0) : y = x :=
  hx.eq_of_inseparable (F.inseparable_of_thresholdEDist_eq_zero floor x y hzero)

/-- At a regular point above the floor the zero-distance relation is exactly
equality of the actual spacetime points. -/
theorem thresholdEDist_eq_zero_iff_of_isRegularPoint (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime) (hx : F.IsRegularPoint x)
    (hfloor : floor ≤ ((x.time : ℝ) : WithBot ℝ)) :
    F.thresholdEDist floor x y = 0 ↔ x = y := by
  constructor
  · exact fun h => (hx.eq_of_thresholdEDist_eq_zero floor h).symm
  · rintro rfl
    exact F.thresholdEDist_self floor x hfloor

end Bamler.MetricFlow
