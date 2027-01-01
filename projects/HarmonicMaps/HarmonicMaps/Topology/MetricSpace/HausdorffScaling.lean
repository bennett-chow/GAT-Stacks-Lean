/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exact Hausdorff-distance scaling under a map with an explicit distance factor. -/
open Set
open scoped NNReal ENNReal
noncomputable section

namespace Metric

/-- An explicit nonzero finite distance factor scales extended Hausdorff
distance exactly, including empty sets and infinite distances. The explicit
factor avoids choosing a different default ratio on a trivial source space. -/
theorem hausdorffEDist_image_of_edist_eq_mul
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) {K : ℝ≥0} (hK : K ≠ 0)
    (hf : ∀ x y, edist (f x) (f y) = (K : ℝ≥0∞) * edist x y)
    (s t : Set X) :
    hausdorffEDist (f '' s) (f '' t) = (K : ℝ≥0∞) * hausdorffEDist s t := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hK
  have hinf (x : X) (a : Set X) :
      infEDist (f x) (f '' a) = (K : ℝ≥0∞) * infEDist x a := by
    simp only [infEDist, iInf_image, hf,
      ENNReal.mul_iInf_of_ne hK0 ENNReal.coe_ne_top]
  simp only [hausdorffEDist_def, iSup_image, hinf,
    ← ENNReal.mul_iSup]
  rcases le_total (⨆ x ∈ s, infEDist x t) (⨆ y ∈ t, infEDist y s) with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (mul_le_mul_right h (K : ℝ≥0∞))]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (mul_le_mul_right h (K : ℝ≥0∞))]

end Metric
