/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Gaining strictness before smoothing

Mix a function satisfying weak mean inequalities with a fixed strict
reference. The positive margin may depend on the point. The cost in
the uniform norm only uses a bound on the difference of the functions.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {f a : Y → ℝ} {s c : ℝ}

/-- A convex combination of a weak and a strict test gains the
corresponding fraction of the strict margin. -/
theorem LeviMean.Tests.mix {d : LeviMean Y} (hf : d.Tests 0 f) (ha : d.Tests c a)
    (cf : ContinuousOn f d.carrier) (ca : ContinuousOn a d.carrier)
    (hs : 0 ≤ s) (one : s ≤ 1) :
    d.Tests (s * c) (fun y => (1 - s) * f y + s * a y) := by
  have fi := d.integrable cf
  have ai := d.integrable ca
  unfold LeviMean.Tests at *
  rw [integral_add (fi.const_mul _) (ai.const_mul _), integral_const_mul, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr one),
    mul_le_mul_of_nonneg_left ha hs]

/-- Use the intersection of the two neighborhoods at each point. -/
theorem HasMeanBoundAt.mix_strict {I : Type*} {D : I → LeviMean Y} {x : Y}
    (hf : HasMeanBoundAt D 0 x f) (ha : HasStrictMeans D x a)
    (hs : 0 < s) (one : s ≤ 1) :
    HasStrictMeans D x (fun y => (1 - s) * f y + s * a y) := by
  obtain ⟨U, hu, cf, tf⟩ := hf
  obtain ⟨b, hb, V, hv, ca, ta⟩ := ha
  refine ⟨s * b, mul_pos hs hb, U ∩ V, inter_mem hu hv, ?_, fun i hi => ?_⟩
  · exact (continuousOn_const.mul (cf.mono inter_subset_left)).add
      (continuousOn_const.mul (ca.mono inter_subset_right))
  · have hl := hi.trans inter_subset_left
    have hr := hi.trans inter_subset_right
    exact (tf i hl).mix (ta i hr) (cf.mono hl) (ca.mono hr) hs.le one

/-- Uniform error after both mixing and one-sided approximation of
the mixture. This is a scalar estimate at each point. -/
theorem abs_sub_of_approximate_mixture {u a b M s ε : ℝ} (hs : 0 ≤ s) (diff : |a - u| ≤ M)
    (lower : (1 - s) * u + s * a ≤ b) (upper : b ≤ (1 - s) * u + s * a + ε) :
    |b - u| ≤ ε + s * M := by
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp diff).1 hs
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp diff).2 hs
  rw [abs_le]
  constructor <;> linarith

end Real
