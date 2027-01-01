/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Threshold-one spacetime transport distance

This is the min--max expression in Fang--Li, arXiv:2510.12398v3,
Definition 3.2, applied to an actual metric flow. A `WithBot ℝ` comparison
floor includes the infinite-past convention. The value is extended nonnegative:
an empty comparison set or infinite transport costs cannot silently become zero.
Separation and finiteness are separate geometric obligations.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal
universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- The time and transport cost of one admissible common-past comparison. -/
def thresholdCost (F : MetricFlow.{u} I) (x y : F.SpaceTime) (s : I)
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) : ℝ≥0∞ :=
  max (ENNReal.ofReal (Real.sqrt (max (x.time : ℝ) (y.time : ℝ) - s)))
    (wassersteinOnePrimal (F.kernelProbability s x.time hsx x.point)
      (F.kernelProbability s y.time hsy y.point))

/-- The threshold-one distance with the comparison floor retained explicitly.
The bottom floor allows every available common-past comparison time. -/
def thresholdEDist (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (x y : F.SpaceTime) : ℝ≥0∞ :=
  ⨅ (s : I) (_ : floor ≤ ((s : ℝ) : WithBot ℝ))
    (hsx : s ≤ x.time) (hsy : s ≤ y.time), F.thresholdCost x y s hsx hsy

/-- Every admissible comparison bounds the distance from above. -/
theorem thresholdEDist_le_cost (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (x y : F.SpaceTime) (s : I) (hf : floor ≤ ((s : ℝ) : WithBot ℝ))
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) :
    F.thresholdEDist floor x y ≤ F.thresholdCost x y s hsx hsy :=
  iInf_le_of_le s (iInf_le_of_le hf (iInf_le_of_le hsx (iInf_le _ hsy)))

/-- The individual comparison cost is symmetric, including infinite costs. -/
theorem thresholdCost_comm (F : MetricFlow.{u} I) (x y : F.SpaceTime) (s : I)
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) :
    F.thresholdCost x y s hsx hsy = F.thresholdCost y x s hsy hsx := by
  simp only [thresholdCost, max_comm (x.time : ℝ) (y.time : ℝ),
    wassersteinOnePrimal_comm]

/-- Symmetry does not require existence of an admissible comparison. -/
theorem thresholdEDist_comm (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (x y : F.SpaceTime) : F.thresholdEDist floor x y = F.thresholdEDist floor y x := by
  have h (x y : F.SpaceTime) : F.thresholdEDist floor x y ≤ F.thresholdEDist floor y x := by
    refine le_iInf fun s => le_iInf fun hf => le_iInf fun hsy => le_iInf fun hsx => ?_
    rw [← F.thresholdCost_comm x y s hsx hsy]
    exact F.thresholdEDist_le_cost floor x y s hf hsx hsy
  exact le_antisymm (h x y) (h y x)

/-- Every point at or above the comparison floor has zero self-distance. -/
theorem thresholdEDist_self (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (x : F.SpaceTime) (hx : floor ≤ ((x.time : ℝ) : WithBot ℝ)) :
    F.thresholdEDist floor x x = 0 := by
  apply le_antisymm _ zero_le
  have h := F.thresholdEDist_le_cost floor x x x.time hx le_rfl le_rfl
  simpa only [thresholdCost, max_self, sub_self, Real.sqrt_zero, ENNReal.ofReal_zero,
    wassersteinOnePrimal_self] using h

/-- The time difference is controlled before imposing any noncollapsing or
regularity assumptions. -/
theorem sqrt_time_difference_le_thresholdEDist (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime) :
    ENNReal.ofReal (Real.sqrt |(x.time : ℝ) - y.time|) ≤ F.thresholdEDist floor x y := by
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hsx => le_iInf fun hsy => ?_
  apply le_trans _ (le_max_left _ _)
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  apply abs_le.mpr
  have hx : (s : ℝ) ≤ x.time := hsx
  have hy : (s : ℝ) ≤ y.time := hsy
  constructor <;> linarith [le_max_left (x.time : ℝ) (y.time : ℝ),
    le_max_right (x.time : ℝ) (y.time : ℝ)]

/-- Moving the comparison floor forward can only increase the distance. -/
theorem thresholdEDist_mono_floor (F : MetricFlow.{u} I) {a b : WithBot ℝ}
    (hab : a ≤ b) (x y : F.SpaceTime) : F.thresholdEDist a x y ≤ F.thresholdEDist b x y := by
  refine le_iInf fun s => le_iInf fun hf => le_iInf fun hsx => le_iInf fun hsy => ?_
  exact F.thresholdEDist_le_cost a x y s (hab.trans hf) hsx hsy

/-- A point below the comparison floor has no admissible comparison times;
the resulting extended distance is infinite. -/
theorem thresholdEDist_eq_top_of_time_lt_floor (F : MetricFlow.{u} I)
    (floor : WithBot ℝ) (x y : F.SpaceTime)
    (hx : ((x.time : ℝ) : WithBot ℝ) < floor) : F.thresholdEDist floor x y = ⊤ := by
  apply top_unique
  refine le_iInf fun s => le_iInf fun hf => le_iInf fun hsx => le_iInf fun _ => ?_
  have ht : ((s : ℝ) : WithBot ℝ) ≤ ((x.time : ℝ) : WithBot ℝ) := by exact_mod_cast hsx
  exact False.elim ((not_le_of_gt hx) (hf.trans ht))

private theorem sqrt_time_triangle {x y z s r : ℝ}
    (hsx : s ≤ x) (hsy : s ≤ y) (hry : r ≤ y) (hrz : r ≤ z) :
    Real.sqrt (max x z - min s r) ≤
      Real.sqrt (max x y - s) + Real.sqrt (max y z - r) := by
  have ha : 0 ≤ max x y - s := sub_nonneg.mpr (hsx.trans (le_max_left x y))
  have hb : 0 ≤ max y z - r := sub_nonneg.mpr (hrz.trans (le_max_right y z))
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hab := mul_nonneg (Real.sqrt_nonneg (max x y - s))
    (Real.sqrt_nonneg (max y z - r))
  rcases le_total s r with hsr | hrs
  · rw [min_eq_left hsr]
    apply (sub_le_iff_le_add).mpr
    apply max_le <;> nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hab,
      le_max_left x y, le_max_right x y, le_max_right y z, hry]
  · rw [min_eq_right hrs]
    apply (sub_le_iff_le_add).mpr
    apply max_le <;> nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hab,
      le_max_left x y, le_max_left y z, le_max_right y z, hsy]

private theorem thresholdCost_triangle_min (F : MetricFlow.{u} I)
    (x y z : F.SpaceTime) (s r : I)
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) (hry : r ≤ y.time) (hrz : r ≤ z.time) :
    F.thresholdCost x z (min s r) ((min_le_left s r).trans hsx)
      ((min_le_right s r).trans hrz) ≤
        F.thresholdCost x y s hsx hsy + F.thresholdCost y z r hry hrz := by
  apply max_le
  · calc
      _ ≤ ENNReal.ofReal (Real.sqrt (max (x.time : ℝ) y.time - s) +
          Real.sqrt (max (y.time : ℝ) z.time - r)) :=
        ENNReal.ofReal_le_ofReal (sqrt_time_triangle hsx hsy hry hrz)
      _ = ENNReal.ofReal (Real.sqrt (max (x.time : ℝ) y.time - s)) +
          ENNReal.ofReal (Real.sqrt (max (y.time : ℝ) z.time - r)) :=
        ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · have hxy := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      (min s r) s x.time y.time (min_le_left s r) hsx hsy x.point y.point
    have hyz := F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      (min s r) r y.time z.time (min_le_right s r) hry hrz y.point z.point
    have ht := wassersteinOnePrimal_triangle
      (F.kernelProbability (min s r) x.time ((min_le_left s r).trans hsx) x.point)
      (F.kernelProbability (min s r) y.time ((min_le_left s r).trans hsy) y.point)
      (F.kernelProbability (min s r) z.time ((min_le_right s r).trans hrz) z.point)
    exact (ht.trans (add_le_add hxy hyz)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The triangle inequality follows from comparison at the earlier of the two
chosen past times. It needs neither a minimizing time nor continuity in time. -/
theorem thresholdEDist_triangle (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (x y z : F.SpaceTime) :
    F.thresholdEDist floor x z ≤ F.thresholdEDist floor x y + F.thresholdEDist floor y z := by
  unfold thresholdEDist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun r => le_iInf fun hrf => le_iInf fun hry => le_iInf fun hrz =>
    le_iInf fun s => le_iInf fun hsf => le_iInf fun hsx => le_iInf fun hsy => ?_
  have hfloor : floor ≤ (((min s r : I) : ℝ) : WithBot ℝ) := by
    rcases le_total s r with h | h
    · simpa only [min_eq_left h] using hsf
    · simpa only [min_eq_right h] using hrf
  exact (F.thresholdEDist_le_cost floor x z (min s r) hfloor
    ((min_le_left s r).trans hsx) ((min_le_right s r).trans hrz)).trans
      (thresholdCost_triangle_min F x y z s r hsx hsy hry hrz)

/-- The threshold formula supplies a pseudometric with extended distances on
the points above its floor. This is explicit data, not a replacement instance
for the existing natural topology of a metric flow. -/
@[instance_reducible] def thresholdPseudoEMetricSpace (F : MetricFlow.{u} I) (floor : WithBot ℝ) :
    PseudoEMetricSpace {x : F.SpaceTime // floor ≤ ((x.time : ℝ) : WithBot ℝ)} where
  edist x y := F.thresholdEDist floor x.val y.val
  edist_self x := F.thresholdEDist_self floor x.val x.property
  edist_comm x y := F.thresholdEDist_comm floor x.val y.val
  edist_triangle x y z := F.thresholdEDist_triangle floor x.val y.val z.val

end Bamler.MetricFlow
