/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! # The second half of a radial segment

The one-dimensional integration in the segment inequality of Cheeger and Colding
(Theorem 2.11). On a fixed ray, ℓ is the radius of the endpoint and s is the
radius of the point being counted. The polar density comparison is an input.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RicciFlow.Geometry.SegmentSlices

/-- At a fixed radius s, the admissible endpoints have total length at most c/2.
The slice at s = c/2 has exactly this length. -/
-- BEGIN READER slice_width
theorem slice_width (s c : ℝ) :
    min (2 * s) c - s ≤ c / 2 := by
  linarith [min_le_left (2 * s) c, min_le_right (2 * s) c]
-- END READER slice_width

/-- Integrate the contributions from the second halves of all segments on one ray.
Here J is the radial volume density and G is the nonnegative function on the ray.
The open interval excludes the pole and the cut point. -/
-- BEGIN READER radial_half_integral
theorem radial_half_integral {c : ℝ} {C : ℝ≥0∞} {J G : ℝ → ℝ≥0∞}
    (hJ : Measurable J) (hG : Measurable G)
    (compare : ∀ ℓ ∈ Ioo 0 c, ∀ s ∈ Icc (ℓ / 2) ℓ, J ℓ ≤ C * J s) :
    (∫⁻ ℓ in Ioo 0 c, J ℓ * ∫⁻ s in Icc (ℓ / 2) ℓ, G s) ≤
      C * ENNReal.ofReal (c / 2) * ∫⁻ s in Ioo 0 c, J s * G s := by
  let F (ℓ s : ℝ) := (Icc (ℓ / 2) ℓ).indicator (fun r => J ℓ * G r) s
  have hF : Measurable (Function.uncurry F) := by
    let W := {p : ℝ × ℝ | p.1 / 2 ≤ p.2 ∧ p.2 ≤ p.1}
    have hW : MeasurableSet W :=
      (measurableSet_le (measurable_fst.div_const 2) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    change Measurable (W.indicator (fun p => J p.1 * G p.2))
    exact ((hJ.comp measurable_fst).mul (hG.comp measurable_snd)).indicator hW
  calc
    _ = ∫⁻ ℓ in Ioo 0 c, ∫⁻ s in Ioo 0 c, F ℓ s := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro ℓ hℓ
      have sub : Icc (ℓ / 2) ℓ ⊆ Ioo 0 c := by
        intro s hs
        exact ⟨lt_of_lt_of_le (half_pos hℓ.1) hs.1, hs.2.trans_lt hℓ.2⟩
      dsimp only [F]
      rw [setLIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_left sub,
        lintegral_const_mul _ hG]
    _ = ∫⁻ s in Ioo 0 c, ∫⁻ ℓ in Ioo 0 c, F ℓ s :=
      lintegral_lintegral_swap (f := F) hF.aemeasurable
    _ ≤ ∫⁻ s in Ioo 0 c, C * ENNReal.ofReal (c / 2) * (J s * G s) := by
      apply lintegral_mono
      intro s
      let U := Icc s (min (2 * s) c)
      let K := C * J s * G s
      calc
        _ ≤ ∫⁻ ℓ in Ioo 0 c, U.indicator (fun _ => K) ℓ := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro ℓ hℓ
          by_cases hs : s ∈ Icc (ℓ / 2) ℓ
          · have hU : ℓ ∈ U := ⟨hs.2, le_min (by linarith [hs.1]) hℓ.2.le⟩
            rw [show F ℓ s = J ℓ * G s from indicator_of_mem hs _,
              indicator_of_mem hU]
            exact mul_le_mul_left (compare ℓ hℓ s hs) (G s)
          · rw [show F ℓ s = 0 from indicator_of_notMem hs _]
            exact zero_le
        _ ≤ ∫⁻ ℓ, U.indicator (fun _ => K) ℓ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = K * ENNReal.ofReal (min (2 * s) c - s) := by
          unfold U
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
        _ ≤ K * ENNReal.ofReal (c / 2) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (slice_width s c)) K
        _ = _ := by
          unfold K
          ac_rfl
    _ = _ := lintegral_const_mul _ (hJ.mul hG)
-- END READER radial_half_integral

end RicciFlow.Geometry.SegmentSlices
