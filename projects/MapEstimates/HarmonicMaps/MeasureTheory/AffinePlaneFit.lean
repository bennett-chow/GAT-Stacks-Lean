/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer of nonnegative affine-plane fitting integrals

The actual restricted measure and constant remainder are retained, including
infinite mass. -/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace MeasureTheory

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transfer the retained spatial fit for the same arbitrary measure. The
constant remainder multiplies the actual sampling mass, without a finiteness
or integrability premise. -/
theorem Measure.lintegral_infDist_affine_image_sq_le_of_remainder
    (μ : Measure α) (S : Set α) (hS : MeasurableSet S) (ξ : α → E) (χ : α → F)
    (L : AffineSubspace ℝ E) [Nonempty L] [L.direction.HasOrthogonalProjection]
    (A : E →ᵃ[ℝ] F) {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hlinear : ∀ v : E, ‖A.linear v‖ ≤ β * ‖v‖)
    (herror : ∀ q ∈ S, ‖χ q - A (ξ q)‖ ≤ ε) :
    (∫⁻ q in S, ENNReal.ofReal (infDist (χ q) (L.map A : Set F) ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * β ^ 2) *
          (∫⁻ q in S, ENNReal.ofReal (infDist (ξ q) (L : Set E) ^ 2) ∂μ) +
        ENNReal.ofReal (2 * ε ^ 2) * μ S := by
  have hpoint (q : α) (hq : q ∈ S) :
      ENNReal.ofReal (infDist (χ q) (L.map A : Set F) ^ 2) ≤
        ENNReal.ofReal (2 * β ^ 2) *
            ENNReal.ofReal (infDist (ξ q) (L : Set E) ^ 2) +
          ENNReal.ofReal (2 * ε ^ 2) := by
    have hp := L.infDist_map_le_of_norm_sub_le A hlinear (ξ q) (χ q) (herror q hq)
    have hd : 0 ≤ infDist (ξ q) (L : Set E) := infDist_nonneg
    have ht : 0 ≤ β * infDist (ξ q) (L : Set E) + ε :=
      add_nonneg (mul_nonneg hβ hd) hε
    have hs := (sq_le_sq₀ (show 0 ≤ infDist (χ q) (L.map A : Set F) from
      infDist_nonneg) ht).mpr hp
    have hsq : infDist (χ q) (L.map A : Set F) ^ 2 ≤
        (2 * β ^ 2) * infDist (ξ q) (L : Set E) ^ 2 + 2 * ε ^ 2 := by
      nlinarith [sq_nonneg (β * infDist (ξ q) (L : Set E) - ε)]
    calc
      _ ≤ ENNReal.ofReal
          ((2 * β ^ 2) * infDist (ξ q) (L : Set E) ^ 2 + 2 * ε ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
      _ ≤ ENNReal.ofReal ((2 * β ^ 2) * infDist (ξ q) (L : Set E) ^ 2) +
          ENNReal.ofReal (2 * ε ^ 2) := ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * β ^ 2)]
  calc
    _ ≤ ∫⁻ q in S, ENNReal.ofReal (2 * β ^ 2) *
          ENNReal.ofReal (infDist (ξ q) (L : Set E) ^ 2) +
            ENNReal.ofReal (2 * ε ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) hS] with q hq
      exact hpoint q hq
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const, Measure.restrict_apply_univ]

end MeasureTheory
end
