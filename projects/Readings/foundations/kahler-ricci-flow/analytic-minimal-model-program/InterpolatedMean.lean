/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanPrimitive
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Using the final background as the scale of the tests

The scale is the mean excess of a local primitive of the final form.
For a flat product one uses the final form after subtracting the
prescribed flat lower bound. Shortening the clock interpolates the
old correction with that scale.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Real.LeviMean

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {d : LeviMean Y} {f a b : Y → ℝ} {t : ℝ}

/-- Change only the mean correction. Points, measures, carriers and the
scale are independent of the clock. -/
noncomputable def interpolate (d : LeviMean Y) (t : ℝ) : LeviMean Y :=
  { d with background := (1 - t) * d.background + t * d.scale }

/-- The scaled input has precisely the guaranteed margin t even when
the old input only satisfies the weak tests. -/
theorem Tests.interpolate (h : d.Tests 0 f) (ht : t ≤ 1) :
    (d.interpolate t).Tests t (fun y => (1 - t) * f y) := by
  change (1 - t) * f d.center + t * d.scale ≤ (∫ y, (1 - t) * f y ∂d.μ) +
    ((1 - t) * d.background + t * d.scale)
  rw [integral_const_mul]
  unfold Tests at h
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)]

/-- A common family of charts suffices for every shortened step. The
interpolated local potential is the same convex combination as the
interpolated mean correction. -/
theorem Represents.interpolate [T2Space Y] [OpensMeasurableSpace Y]
    (h : d.Represents a b) (ha : ContinuousOn a d.carrier)
    (hb : ContinuousOn b d.carrier) (t : ℝ) :
    (d.interpolate t).Represents (fun y => (1 - t) * a y + t * b y) b := by
  refine ⟨?_, h.2⟩
  change (1 - t) * d.background + t * d.scale =
    (∫ y, (1 - t) * a y + t * b y ∂d.μ) - ((1 - t) * a d.center + t * b d.center)
  simp only [h.1, h.2, integral_add ((d.integrable ha).const_mul (1 - t))
    ((d.integrable hb).const_mul t), integral_const_mul]
  ring

/-- On the regular locus a local weak mean bound for the old background
becomes a strict bound for the interpolated one. -/
theorem strict_of_weak {I : Type*} {D : I → LeviMean Y} {x : Y}
    (weak : HasMeanBoundAt D 0 x f) (ht : 0 < t) (one : t ≤ 1) :
    HasStrictMeans (fun i => (D i).interpolate t) x (fun y => (1 - t) * f y) := by
  obtain ⟨U, hu, cf, test⟩ := weak
  exact ⟨t, ht, U, hu, continuousOn_const.mul cf, fun i hi => (test i hi).interpolate one⟩

end Real.LeviMean
